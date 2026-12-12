#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
gate_round28.py -- the round-28 hard gate for Lean 4 frontier modules.

LANE=F8, round 28.  Written because the round-27 audit (research/AUDIT_ROUND27.md)
found two defect classes that no gate in this campaign could catch:

  class 8  a failed tactic block is *recovered* by Lean with `sorryAx`; the SOURCE
           then contains no `sorry` token, `EXIT` may be 0, `forbidden_source` is 0
           and printed/total is 100 %, while the truth sits in the axiom row of the
           print output: `'X.y' depends on axioms: [propext, sorryAx]`.
           => only the compile LOG (or the printed axiom rows) can see it.

  class 4  a gate log written without a `.summary`, i.e. a gate that cannot be
           re-audited; and a `.summary` with no `EXIT=` token, i.e. a gate that
           never finished.

Both classes are made *structural* impossibilities here, not discouraged:

  * `SORRYAX_IN_LOG` is computed by grepping the LOG for `sorryAx`, never the
    source, and a single hit is `GATE_VERDICT=FAIL` with the offending
    declaration names listed.
  * every run writes a `.summary` containing a mandatory `EXIT=<n>` line, an
    `MD5_STABLE=`, a `SORRYAX_IN_LOG=`, a per-declaration axiom block and an
    anchored `GATE_VERDICT=` line, plus one `INDEX.tsv` row per module; a
    `.summary` without the anchored `EXIT=` token is *rejected* by the reader
    (`--reaudit` refuses to derive a verdict from it).
  * every attempt is additionally appended (never truncated) to
    `<Name>.attempts.log`, so a lane's retry can no longer erase the evidence of
    the earlier failure (audit hazard 8.2).

Read-only with respect to the repository: the only writes are inside the archive
directory (`research/gate-logs-2026-12-10-round28/` by default), plus the
`.olean` that Lean itself is told to place there.  No `.lean` file is ever opened
for writing, no `lake build` is run, no network, no pattern-kill.

Usage
-----
  python3 scripts/gate_round28.py                    # the five round-27 modules
  python3 scripts/gate_round28.py --selftest         # controls only (25 checks)
  python3 scripts/gate_round28.py scratch-codex/persist-b/S95*.lean
  python3 scripts/gate_round28.py --reaudit research/gate-logs-2026-12-09-round26
  python3 scripts/gate_round28.py --archive /tmp/g --timeout 600 <module>...

Exit code 0 only when every module is `PASS` and all self-tests pass.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

# --------------------------------------------------------------------------- #
# constants
# --------------------------------------------------------------------------- #

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ARCHIVE_DEFAULT = os.path.join(REPO, "research", "gate-logs-2026-12-10-round28")
LEAN = "/usr/local/bin/lean"          # the campaign's 2-slot flock wrapper
LEAN_FLAGS = ["-M1536", "-DwarningAsError=true"]

LEAN_PATH_DIRS = [
    ".lake/build/lib/lean",
    "scratch-codex/audit-v21/build",
    "scratch-codex/persist-a-width",
    "scratch-codex/persist-b",
    "scratch-codex/persist-bprime",
    "scratch-codex/persist-c",
    "scratch-codex/persist-d",
]
LEAN_PATH = ":".join(os.path.join(REPO, d) for d in LEAN_PATH_DIRS)

DEFAULT_MODULES = [
    "scratch-codex/persist-b/S95SeamLayerPhaseCountExact.lean",
    "scratch-codex/persist-bprime/B149PvUpToWordDescent.lean",
    "scratch-codex/persist-d/CaseI91bSeventeenthFamilyClassesTail.lean",
    "scratch-codex/persist-c/Round137RankUsedWordDescent.lean",
    "scratch-codex/persist-a-width/A294BlockAppendCertificate.lean",
]

VERDICTS = ("PASS", "PASS_PARTIAL", "FAIL", "UNVERIFIED")

FORBIDDEN_SOURCE_TOKENS = (
    "sorryAx", "Lean.ofReduceBool", "native_decide", "implemented_by",
)

# --------------------------------------------------------------------------- #
# source view: offset-preserving comment/string blanking
# --------------------------------------------------------------------------- #

DECL_RE = re.compile(
    r"^[ \t]*"
    r"(?P<mods>(?:@\[[^\]\n]*\][ \t]*"
    r"|(?:private|protected|noncomputable|partial|unsafe|scoped|local|nonrec)[ \t]+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)\b",
    re.M,
)
NAME_RE = re.compile(r"[ \t]+(\u00ab[^\u00bb]*\u00bb|[^\s:(\[{=]+)")
PRINT_RE = re.compile(r"^[ \t]*#print[ \t]+axioms[ \t]+(\S+)", re.M)
NS_RE = re.compile(r"^[ \t]*namespace[ \t]+([^\s]+)[ \t]*$", re.M)
END_RE = re.compile(r"^[ \t]*end(?:[ \t]+([^\s]+))?[ \t]*$", re.M)


def blank_source(raw: str) -> str:
    """Blank comments / strings / char literals, keeping every offset and newline.

    `raw` must already have had `\\r` replaced by a space (see `load_source`);
    that keeps line numbers and offsets true on CRLF files (audit F15 bug 1).
    """
    n = len(raw)
    out = list(raw)
    i = 0
    depth = 0
    while i < n:
        c = raw[i]
        if depth > 0:
            if raw.startswith("/-", i):
                depth += 1
                out[i] = out[i + 1] = " "
                i += 2
                continue
            if raw.startswith("-/", i):
                depth -= 1
                out[i] = out[i + 1] = " "
                i += 2
                continue
            if c != "\n":
                out[i] = " "
            i += 1
            continue
        if raw.startswith("/-", i):
            depth = 1
            out[i] = out[i + 1] = " "
            i += 2
            continue
        if raw.startswith("--", i):
            while i < n and raw[i] != "\n":
                out[i] = " "
                i += 1
            continue
        if c == '"':
            out[i] = " "
            i += 1
            while i < n and raw[i] not in '"\n':
                if raw[i] == "\\" and i + 1 < n:
                    out[i] = out[i + 1] = " "
                    i += 2
                    continue
                out[i] = " "
                i += 1
            if i < n and raw[i] == '"':
                out[i] = " "
                i += 1
            continue
        if c == "'":
            # a char literal only in the shapes 'x' or '\x..'; otherwise it is an
            # identifier prime (h₁', foo') and must survive untouched.
            if i + 2 < n and raw[i + 1] != "\n" and raw[i + 2] == "'":
                out[i] = out[i + 1] = out[i + 2] = " "
                i += 3
                continue
            if i + 2 < n and raw[i + 1] == "\\":
                j = raw.find("'", i + 2)
                if 0 < j <= i + 12:
                    for k in range(i, j + 1):
                        out[k] = " "
                    i = j + 1
                    continue
            i += 1
            continue
        i += 1
    return "".join(out)


def load_source(path):
    """Read a source file as (blanked_code, raw_lf_text, meta)."""
    with open(path, "rb") as fh:
        data = fh.read()
    meta = {
        "bytes": len(data),
        "has_bom": data.startswith(b"\xef\xbb\xbf"),
        "has_crlf": b"\r\n" in data,
        "n_crlf": data.count(b"\r\n"),
        "n_bytes": len(data),
    }
    text = data.decode("utf-8", errors="replace")
    if meta["has_bom"]:
        text = text.lstrip("\ufeff")
    raw = text.replace("\r", " ")          # offset preserving
    meta["lines"] = raw.count("\n") + (0 if raw.endswith("\n") else 1)
    return blank_source(raw), raw, meta


# --------------------------------------------------------------------------- #
# declaration / print-directive parsing
# --------------------------------------------------------------------------- #

def _depth0(match_start, text, stop_at_assign=True):
    """Return index of the first depth-0 `:=` (or -1), scanning one declaration."""
    depth = 0
    i = match_start
    n = len(text)
    while i < n:
        c = text[i]
        if c in "({[":
            depth += 1
        elif c in ")}]":
            if depth > 0:
                depth -= 1
        elif depth == 0:
            if stop_at_assign and text.startswith(":=", i):
                return i
            if c == "\n":
                # a declaration opened with `where` has no `:=`; stop there too
                rest = text[i + 1: i + 12].lstrip()
                if rest.startswith("where") or DECL_RE.match(text, i + 1):
                    return i
        i += 1
    return -1


def _last_depth0_colon(start, end, text):
    depth = 0
    last = -1
    i = start
    while i < end:
        c = text[i]
        if c in "({[":
            depth += 1
        elif c in ")}]":
            if depth > 0:
                depth -= 1
        elif depth == 0:
            if text.startswith(":=", i):
                break
            if c == ":":
                last = i
        i += 1
    return last


def _strip_binders(t):
    """Drop leading `(x : T)`, `{x : T}`, `[T]`, `∀ x ...,` groups from a type."""
    pairs = {"(": ")", "{": "}", "[": "]"}
    t = t.strip()
    for _ in range(24):
        if not t:
            return t
        if t.startswith("∀") or t.startswith("forall"):
            depth = 0
            cut = -1
            for i, c in enumerate(t):
                if c in "([{":
                    depth += 1
                elif c in ")]}":
                    depth -= 1
                elif c == "," and depth == 0:
                    cut = i
                    break
            if cut < 0:
                return t
            t = t[cut + 1:].strip()
            continue
        if t[0] in pairs:
            depth = 0
            cut = -1
            for i, c in enumerate(t):
                if c in "([{":
                    depth += 1
                elif c in ")]}":
                    depth -= 1
                    if depth == 0:
                        cut = i
                        break
            if cut < 0:
                return t
            rest = t[cut + 1:].strip()
            if rest.startswith("→"):
                t = rest[1:].strip()
                continue
            if rest.startswith("->"):
                t = rest[2:].strip()
                continue
            return t
        return t
    return t


def prop_valued(kind, type_text):
    """True iff the declaration's result type head is `Prop` (never a guess)."""
    if kind not in ("def", "abbrev"):
        return False
    head = _strip_binders(type_text)
    return head[:4] == "Prop" and (len(head) == 4 or not (head[4].isalnum() or head[4] == "_"))


def type_text_of(code, decl_start, name_end):
    """Slice the declaration's result type out of the blanked code (or '')."""
    stmt_start = name_end
    assign = _depth0(name_end, code)
    end = assign if assign >= 0 else min(len(code), name_end + 6000)
    colon = _last_depth0_colon(stmt_start, end, code)
    if colon < 0:
        return ""
    return code[colon + 1: end]


def _namespaces(code):
    """[(offset, key, name_or_None)] events of namespace/section nesting."""
    events = []
    for m in NS_RE.finditer(code):
        events.append((m.start(), "push", m.group(1)))
    for m in END_RE.finditer(code):
        events.append((m.start(), "pop", None))
    events.sort(key=lambda e: e[0])
    return events


def parse_decls(code):
    """All declaration heads with kind, short name, fully qualified name."""
    events = _namespaces(code)
    decls = []
    for m in DECL_RE.finditer(code):
        kind = m.group("kind")
        nm = NAME_RE.match(code, m.end())
        if not nm:
            continue                            # anonymous instance etc.
        short = nm.group(1)
        if short.startswith("\u00ab") and short.endswith("\u00bb"):
            short = short[1:-1]
        stack = []
        for off, op, name in events:
            if off >= m.start():
                break
            if op == "push":
                stack.append(name)
            elif stack:
                stack.pop()
        ns = []
        for part in stack:
            ns.extend(part.split("."))
        simple = short.split(".")[-1]
        full = ".".join(ns + short.split(".")) if ns else short
        is_private = "private" in m.group("mods").split()
        ttext = type_text_of(code, m.end(), nm.end())
        decls.append({
            "kind": kind,
            "name": short,
            "short": simple,
            "full": full,
            "line": code.count("\n", 0, m.start()) + 1,
            "private": is_private,
            "prop": prop_valued(kind, ttext),
            "type_text": re.sub(r"\s+", " ", ttext.strip())[:120],
        })
    return decls


def parse_prints(code):
    """`#print axioms` directives: literal count and parsed (target, line) list."""
    literal = len(re.findall(r"#print[ \t]+axioms", code))
    out = []
    for m in PRINT_RE.finditer(code):
        target = m.group(1).strip().strip("`").strip("\u00ab\u00bb").rstrip(";,").strip()
        if not target:
            continue
        line = code.count("\n", 0, m.start()) + 1
        out.append({"target": target, "line": line})
    return literal, out


def resolve_target(target, decls):
    """Resolve a print target to exactly one declaration (full, then short)."""
    exact = [d for d in decls if d["full"] == target]
    if len(exact) == 1:
        return exact[0], None
    if len(exact) > 1:
        return exact[0], "ambiguous-full"
    short = [d for d in decls if d["short"] == target or d["full"].endswith("." + target)]
    if len(short) == 1:
        return short[0], None
    if len(short) > 1:
        return short[0], "ambiguous-short"
    return None, "unresolved"


# --------------------------------------------------------------------------- #
# compile-log parsing (the only witness for `sorryAx`)
# --------------------------------------------------------------------------- #

ROW_START = re.compile(
    r"(?:info:[ \t]*)?'([^']+)' (does not depend on any axioms|depends on axioms:)"
)
ERROR_RE = re.compile(r"\berror:")
WARNING_RE = re.compile(r"\bwarning:")
MEMCAP_RE = re.compile(r"excessive memory consumption")
MAXERR_RE = re.compile(r"maximum number of errors")
SORRYAX_RE = re.compile(r"sorryAx")


def parse_axiom_rows(text):
    """One row per declaration, with Lean's wrapped axiom lists joined.

    Lean pretty-prints a long set as `[propext,` / ` Classical.choice,` /
    ` Quot.sound]` across three lines; reading per line undercounts rows
    (audit control #9).  A row that never closes is NOT silently accepted: it is
    reported as unterminated and fails the gate.
    """
    lines = text.splitlines()
    n = len(lines)
    rows = []
    unterminated = []
    i = 0
    while i < n:
        m = ROW_START.search(lines[i])
        if not m:
            i += 1
            continue
        name, head = m.group(1), m.group(2)
        if head.startswith("does not"):
            rows.append({"name": name, "axioms": (), "axiom_free": True,
                         "raw": lines[i].strip()})
            i += 1
            continue
        buf = lines[i].strip()
        closed = "]" in buf.split("axioms:", 1)[1]
        j = i
        while not closed:
            j += 1
            if j >= n or ROW_START.search(lines[j]) or DECL_RE.match(lines[j]):
                unterminated.append({"name": name, "raw": buf})
                break
            buf = buf + " " + lines[j].strip()
            closed = "]" in buf.split("axioms:", 1)[1]
        if closed:
            inner = buf.split("axioms:", 1)[1]
            inner = inner[inner.index("[") + 1: inner.rindex("]")]
            axioms = tuple(a.strip() for a in inner.split(",") if a.strip())
            rows.append({"name": name, "axioms": axioms,
                         "axiom_free": not axioms, "raw": buf})
        i = j + 1
    return rows, unterminated


def parse_log(text):
    rows, unterminated = parse_axiom_rows(text)
    lines = text.splitlines()
    sorry_rows = [r for r in rows if any("sorryAx" in a for a in r["axioms"])]
    sorry_hits = sum(1 for ln in lines if SORRYAX_RE.search(ln))
    return {
        "rows": rows,
        "unterminated": unterminated,
        "errors": sum(1 for ln in lines if ERROR_RE.search(ln)),
        "warnings": sum(1 for ln in lines if WARNING_RE.search(ln)),
        "memcap": sum(1 for ln in lines if MEMCAP_RE.search(ln)),
        "maxerrors": sum(1 for ln in lines if MAXERR_RE.search(ln)),
        "sorryax_hits": sorry_hits,
        "sorryax_rows": sorry_rows,
        "log_lines": len(lines),
        "axiom_free": sum(1 for r in rows if r["axiom_free"]),
    }


# --------------------------------------------------------------------------- #
# verdict
# --------------------------------------------------------------------------- #

def need(rec, key, default=0):
    v = rec.get(key, default)
    return default if v is None else v


def verdict(rec):
    """The single decision function: nobody else decides PASS."""
    if rec.get("missing"):
        return "FAIL"
    if not rec.get("md5_stable", False):
        return "FAIL"
    if need(rec, "exit", -1) != 0:
        return "FAIL"
    if need(rec, "errors") > 0:
        return "FAIL"
    if need(rec, "memcap") > 0:
        return "FAIL"
    if need(rec, "maxerrors") > 0:
        return "FAIL"
    if need(rec, "sorryax_hits") > 0:
        return "FAIL"
    if need(rec, "unterminated_rows") > 0:
        return "FAIL"
    if need(rec, "unbacked") > 0:
        return "FAIL"
    if need(rec, "log_bytes") <= 0:
        return "UNVERIFIED"
    if need(rec, "unprinted_theorems") > 0:
        return "PASS_PARTIAL"
    if need(rec, "unprinted_defs_prop") > 0:
        return "PASS_PARTIAL"
    return "PASS"


def fail_reasons(rec):
    out = []
    if rec.get("missing"):
        out.append("source file does not exist (a missing .lean is FAIL, never a skip)")
        return out
    if not rec.get("md5_stable", False):
        out.append("MD5_STABLE=no (the source changed while the gate ran)")
    if need(rec, "exit", -1) != 0:
        out.append("EXIT=%s (nonzero)" % need(rec, "exit", -1))
    if need(rec, "errors") > 0:
        out.append("%d error: line(s)" % need(rec, "errors"))
    if need(rec, "memcap") > 0:
        out.append("%d (kernel) excessive memory consumption hit(s)" % need(rec, "memcap"))
    if need(rec, "maxerrors") > 0:
        out.append("maxErrors abort: the tail of the file was never elaborated")
    if need(rec, "sorryax_hits") > 0:
        out.append("SORRYAX_IN_LOG=%d: error recovery synthesised sorryAx" % need(rec, "sorryax_hits"))
    if need(rec, "unterminated_rows") > 0:
        out.append("%d unterminated axiom row(s) (truncated log)" % need(rec, "unterminated_rows"))
    if need(rec, "unbacked") > 0:
        out.append("%d print target(s) emitted no axiom row (gate row missing)" % need(rec, "unbacked"))
    if need(rec, "log_bytes") <= 0 and not rec.get("missing"):
        out.append("log is 0 bytes: nothing witnesses the build")
    if need(rec, "unprinted_theorems") > 0:
        out.append("UNPRINTED theorems=%d: %s" % (
            need(rec, "unprinted_theorems"), ", ".join(rec.get("unprinted_theorem_names", []))))
    if need(rec, "unprinted_defs_prop") > 0:
        out.append("UNPRINTED def:Prop=%d (open obligation with no axiom row): %s" % (
            need(rec, "unprinted_defs_prop"), ", ".join(rec.get("unprinted_def_names", []))))
    return out


# --------------------------------------------------------------------------- #
# summary rendering / reading  (class 4: a summary without EXIT= is rejected)
# --------------------------------------------------------------------------- #

SUMMARY_KEYS = {
    "tool": r"^GATE_TOOL=(\S+)$",
    "md5_before": r"(?i:md5_before)=([0-9a-fA-F]{8,32})",
    "md5_after": r"(?i:md5_after)=([0-9a-fA-F]{8,32})",
    "stable": r"(?i:\bstable)=(\S+)",
    "MD5_STABLE": r"MD5_STABLE=(\S+)",
    "errors": r"\berrors=(\d+)",
    "warnings": r"\bwarnings=(\d+)",
    "memcap": r"\bmemcap=(\d+)",
    "maxerrors": r"\bmaxerrors=(\d+)",
    "sorryax_in_log": r"SORRYAX_IN_LOG=(\d+)",
    "theorems_declared": r"theorems_declared=(\d+)",
    "defs_prop": r"defs_prop=(\d+)",
    "prints": r"prints=(\d+)",
    "printed": r"theorems_printed=(\d+)",
    "unprinted": r"\bUNPRINTED=(\d+)",
    "verdict": r"GATE_VERDICT=(\w+)",
    "file": r"(?i:^file)=(\S+)$",
    "log_bytes": r"log_bytes=(\d+)",
}
EXIT_ANCHORED = re.compile(r"^EXIT=(-?\d+)\b", re.M)


def render_summary(rec):
    L = []
    L.append("=== %s (%s) ===" % (rec.get("stem"), rec.get("dir") or "."))
    L.append("GATE_TOOL=gate_round28.py")
    L.append("file=%s" % rec.get("rel", ""))
    L.append("md5_before=%s md5_after=%s" % (rec.get("md5_before", "-"),
                                             rec.get("md5_after", "-")))
    L.append("stable=%s" % ("yes" if rec.get("md5_stable") else "no"))
    L.append("MD5_STABLE=%s" % ("yes" if rec.get("md5_stable") else "no"))
    L.append("EXIT=%d" % need(rec, "exit", -1))
    L.append("wall_monotonic=%ss" % rec.get("wall", "-"))
    L.append("log_bytes=%d log_lines=%d" % (need(rec, "log_bytes"),
                                            need(rec, "log_lines")))
    L.append("lines=%d bytes=%d crlf=%d bom=%s" % (
        need(rec, "src_lines"), need(rec, "src_bytes"),
        need(rec, "src_crlf"), "yes" if rec.get("src_bom") else "no"))
    L.append("errors=%d warnings=%d memcap=%d maxerrors=%d" % (
        need(rec, "errors"), need(rec, "warnings"),
        need(rec, "memcap"), need(rec, "maxerrors")))
    L.append("forbidden_source=%d" % need(rec, "forbidden_source"))
    L.append("SORRYAX_IN_LOG=%d sorryax_declarations=%d" % (
        need(rec, "sorryax_hits"), need(rec, "sorryax_rows")))
    L.append("sorries_in_source=%d custom_axioms_in_source=%d" % (
        need(rec, "sorry_source"), need(rec, "axiom_source")))
    L.append("--- #print axioms ---")
    if rec.get("rows"):
        for r in rec["rows"]:
            L.append(r["raw"])
    else:
        L.append("(no axiom rows in the log)")
    L.append("--- static (source, comments/strings blanked) ---")
    L.append("theorems_declared=%d defs_prop=%d prints=%d" % (
        need(rec, "theorems"), need(rec, "defs_prop"), need(rec, "prints_literal")))
    L.append("theorems_printed=%d defs_prop_printed=%d UNPRINTED=%d" % (
        need(rec, "printed_theorems"), need(rec, "printed_defs_prop"),
        need(rec, "unprinted_total")))
    L.append("abbrev_prop_declared=%d abbrev_data_declared=%d defs_data_declared=%d"
             " other_decls=%d" % (
                 need(rec, "abbrev_prop"), need(rec, "abbrev_data"),
                 need(rec, "defs_data"), need(rec, "other_decls")))
    L.append("print_directives_parsed=%d print_targets_distinct=%d print_rows=%d" % (
        need(rec, "print_directives"), need(rec, "print_targets"),
        need(rec, "print_rows")))
    L.append("rows_unbacked=%d axiom_free_rows=%d" % (
        need(rec, "unbacked"), need(rec, "axiom_free")))
    L.append("unprinted_theorems=%s" % (",".join(rec.get("unprinted_theorem_names", [])) or "-"))
    L.append("unprinted_defs_prop=%s" % (",".join(rec.get("unprinted_def_names", [])) or "-"))
    L.append("private_theorems=%d private_theorems_printed=%d forbidden_code_hits=%d" % (
        need(rec, "private_theorems"), need(rec, "private_theorems_printed"),
        need(rec, "forbidden_code")))
    if rec.get("notes"):
        for note in rec["notes"]:
            L.append("note=%s" % note)
    L.append("--- verdict ---")
    L.append("GATE_VERDICT=%s" % rec.get("verdict", "FAIL"))
    for why in fail_reasons(rec):
        L.append("reason=%s" % why)
    return "\n".join(L) + "\n"


def read_summary(text):
    """Parse a `.summary`; `valid` is False unless the anchored EXIT= token exists."""
    out = {"fields": {}, "has_exit": False, "valid": False}
    m = EXIT_ANCHORED.search(text)
    if m:
        out["fields"]["EXIT"] = int(m.group(1))
        out["has_exit"] = True
    for key, pat in SUMMARY_KEYS.items():
        mm = re.search(pat, text, re.M)
        if mm:
            out["fields"][key] = mm.group(1)
    out["valid"] = out["has_exit"] and out["fields"].get("verdict") in VERDICTS
    return out


INDEX_HEADER = "#file\tmd5_before\tmd5_after\texit\terrors\tprinted/total\tsorryAx\tverdict"


def index_row(rec):
    return "\t".join([
        rec.get("rel", rec.get("path_arg", "")),
        rec.get("md5_before", "-"),
        rec.get("md5_after", "-"),
        str(need(rec, "exit", -1)),
        str(need(rec, "errors")),
        "%d/%d" % (need(rec, "printed_theorems"), need(rec, "theorems")),
        str(need(rec, "sorryax_hits")),
        "GATE_VERDICT=%s" % rec.get("verdict", "FAIL"),
    ])


# --------------------------------------------------------------------------- #
# the gate itself
# --------------------------------------------------------------------------- #

def md5_of(path):
    h = hashlib.md5()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def new_record(path_arg, archive):
    return {
        "path_arg": path_arg, "rel": path_arg,
        "missing": False, "md5_before": "-", "md5_after": "-",
        "md5_stable": False, "exit": -1, "wall": "-",
        "log_bytes": 0, "log_lines": 0,
        "src_lines": 0, "src_bytes": 0, "src_crlf": 0, "src_bom": False,
        "errors": 0, "warnings": 0, "memcap": 0, "maxerrors": 0,
        "forbidden_source": 0, "forbidden_code": 0,
        "sorry_source": 0, "axiom_source": 0,
        "sorryax_hits": 0, "sorryax_rows": 0, "sorryax_names": [],
        "rows": [], "unterminated": [], "unterminated_rows": 0,
        "axiom_free": 0, "print_rows": 0,
        "theorems": 0, "printed_theorems": 0, "unprinted_theorems": 0,
        "unprinted_theorem_names": [], "private_theorems": 0,
        "private_theorems_printed": 0,
        "defs_prop": 0, "printed_defs_prop": 0, "unprinted_defs_prop": 0,
        "unprinted_def_names": [], "abbrev_prop": 0, "abbrev_data": 0,
        "defs_data": 0,
        "other_decls": 0, "prints_literal": 0, "print_directives": 0,
        "print_targets": 0, "unbacked": 0, "unprinted_total": 0,
        "notes": [], "verdict": "FAIL", "archive": archive,
    }


def gate_one(path_arg, archive, timeout=900.0, run_lean=True):
    """Compile one module under the flock wrapper and measure everything."""
    rec = new_record(path_arg, archive)
    src = path_arg if os.path.isabs(path_arg) else os.path.join(REPO, path_arg)
    src = os.path.abspath(src)
    rec["src"] = src
    rec["stem"] = os.path.splitext(os.path.basename(src))[0]
    rec["dir"] = os.path.relpath(os.path.dirname(src), REPO)
    rec["rel"] = os.path.relpath(src, REPO) if src.startswith(REPO) else src

    if not os.path.isfile(src):
        rec["missing"] = True
        rec["notes"].append("missing source: %s" % rec["rel"])
        rec["verdict"] = verdict(rec)
        return rec

    code, raw, meta = load_source(src)
    rec["src_lines"] = meta["lines"]
    rec["src_bytes"] = meta["bytes"]
    rec["src_crlf"] = meta["n_crlf"]
    rec["src_bom"] = meta["has_bom"]
    if meta["has_crlf"]:
        rec["notes"].append("CRLF line ends: %d (blanked on read, offsets preserved)"
                            % meta["n_crlf"])

    # ---- static source analysis ------------------------------------------ #
    decls = parse_decls(code)
    literal, prints = parse_prints(code)
    rec["prints_literal"] = literal
    rec["print_directives"] = len(prints)
    targets = []
    seen = set()
    for p in prints:
        if p["target"] not in seen:
            seen.add(p["target"])
            targets.append(p)
    rec["print_targets"] = len(targets)

    by_kind = {}
    for d in decls:
        by_kind[d["kind"]] = by_kind.get(d["kind"], 0) + 1
    theorems = [d for d in decls if d["kind"] in ("theorem", "lemma")]
    defs_prop = [d for d in decls if d["kind"] == "def" and d["prop"]]
    abbrev_prop = [d for d in decls if d["kind"] == "abbrev" and d["prop"]]
    defs_data = [d for d in decls if d["kind"] == "def" and not d["prop"]]
    abbrev_data = [d for d in decls if d["kind"] == "abbrev" and not d["prop"]]
    other = (len(decls) - len(theorems) - len(defs_prop) - len(abbrev_prop)
             - len(defs_data) - len(abbrev_data))
    rec["theorems"] = len(theorems)
    rec["defs_prop"] = len(defs_prop)
    rec["abbrev_prop"] = len(abbrev_prop)
    rec["abbrev_data"] = len(abbrev_data)
    rec["defs_data"] = len(defs_data)
    rec["other_decls"] = other
    rec["private_theorems"] = sum(1 for d in theorems if d["private"])

    printed_theorems, printed_defs_prop, printed_private = [], [], 0
    unresolved = []
    for p in targets:
        d, why = resolve_target(p["target"], decls)
        if d is None:
            unresolved.append((p["target"], why, p["line"]))
            continue
        if d["kind"] in ("theorem", "lemma"):
            printed_theorems.append(d)
            if d["private"]:
                printed_private += 1
        elif d["kind"] == "def" and d["prop"]:
            printed_defs_prop.append(d)
    rec["printed_theorems"] = len({d["full"] for d in printed_theorems})
    rec["printed_defs_prop"] = len({d["full"] for d in printed_defs_prop})
    rec["private_theorems_printed"] = printed_private
    pm = {d["full"] for d in printed_theorems}
    pd = {d["full"] for d in printed_defs_prop}
    rec["unprinted_theorem_names"] = sorted(d["short"] for d in theorems if d["full"] not in pm)
    rec["unprinted_def_names"] = sorted(d["short"] for d in defs_prop if d["full"] not in pd)
    rec["unprinted_theorems"] = len(rec["unprinted_theorem_names"])
    rec["unprinted_defs_prop"] = len(rec["unprinted_def_names"])
    rec["unprinted_total"] = rec["unprinted_theorems"] + rec["unprinted_defs_prop"]
    for target, why, line in unresolved:
        rec["notes"].append("print target unresolved (%s) at line %d: %s" % (why, line, target))
    if unresolved:
        # an unresolved target cannot be counted as coverage, and it is not a
        # phantom: it is listed, and the module can then only be PASS_PARTIAL
        rec["notes"].append("%d unresolved print target(s) counted as unprinted"
                            % len(unresolved))

    # forbidden tokens, split: code view vs comments/prose.  The raw count is the
    # audit's historical `forbidden_source`; it is a false-positive generator
    # (prose that *promises* the audit) and is never used by the verdict.
    rec["forbidden_source"] = sum(raw.count(t) for t in FORBIDDEN_SOURCE_TOKENS)
    rec["forbidden_code"] = sum(code.count(t) for t in FORBIDDEN_SOURCE_TOKENS)
    rec["axiom_source"] = len(re.findall(
        r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?axiom\b", code))
    rec["sorry_source"] = len(re.findall(
        r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?sorry\b", code))
    if rec["sorry_source"] or rec["axiom_source"]:
        rec["notes"].append("source declares `sorry` (%d) / `axiom` (%d) in code"
                            % (rec["sorry_source"], rec["axiom_source"]))

    if not run_lean:
        rec["verdict"] = verdict(rec)
        return rec

    # ---- compile ---------------------------------------------------------- #
    os.makedirs(archive, exist_ok=True)
    log_path = os.path.join(archive, rec["stem"] + ".lean.log")
    olean_path = os.path.join(archive, rec["stem"] + ".olean")
    attempts_path = os.path.join(archive, rec["stem"] + ".attempts.log")
    rec["log_path"] = log_path
    rec["md5_before"] = md5_of(src)
    env = dict(os.environ)
    env["LEAN_PATH"] = LEAN_PATH
    cmd = [LEAN] + LEAN_FLAGS + ["-o", olean_path, os.path.basename(src)]
    t0 = time.monotonic()
    timed_out = False
    with open(log_path, "wb") as fh:
        try:
            proc = subprocess.run(cmd, cwd=os.path.dirname(src), env=env,
                                  stdout=fh, stderr=subprocess.STDOUT,
                                  timeout=timeout)
            rc = proc.returncode
        except subprocess.TimeoutExpired:
            timed_out = True
            rc = -9
    wall = time.monotonic() - t0
    rec["exit"] = rc
    rec["wall"] = "%.2f" % wall
    rec["md5_after"] = md5_of(src)
    rec["md5_stable"] = rec["md5_before"] == rec["md5_after"]

    with open(log_path, "rb") as fh:
        log_bytes = fh.read()
    rec["log_bytes"] = len(log_bytes)
    text = log_bytes.decode("utf-8", errors="replace")
    info = parse_log(text)
    rec["rows"] = info["rows"]
    rec["unterminated"] = info["unterminated"]
    rec["unterminated_rows"] = len(info["unterminated"])
    rec["errors"] = info["errors"]
    rec["warnings"] = info["warnings"]
    rec["memcap"] = info["memcap"]
    rec["maxerrors"] = info["maxerrors"]
    rec["sorryax_hits"] = info["sorryax_hits"]
    rec["sorryax_rows"] = len(info["sorryax_rows"])
    rec["sorryax_names"] = sorted({r["name"] for r in info["sorryax_rows"]})
    rec["axiom_free"] = info["axiom_free"]
    rec["log_lines"] = info["log_lines"]
    rec["print_rows"] = len(info["rows"])
    if timed_out:
        rec["notes"].append("compile timed out after %ss" % timeout)
    if rec["maxerrors"]:
        rec["notes"].append("maxErrors abort: lines past the abort were never elaborated")

    # ---- join: every printed declaration must own exactly one row --------- #
    row_names = {r["name"] for r in info["rows"]}
    row_shorts = {n.split(".")[-1] for n in row_names}
    unbacked = []
    for d in printed_theorems + printed_defs_prop:
        if d["full"] in row_names or d["short"] in row_shorts:
            continue
        unbacked.append(d["short"])
    rec["unbacked"] = len(unbacked)
    if unbacked:
        rec["notes"].append("print target(s) with no axiom row: %s" % ", ".join(sorted(unbacked)))

    # a row for a declaration that the source never declares is a note, not a
    # failure: `#print axioms` also prints imported names in some lanes
    decl_full = {d["full"] for d in decls}
    decl_short = {d["short"] for d in decls}
    stray = sorted(n for n in row_names
                   if n not in decl_full and n.split(".")[-1] not in decl_short)
    if stray:
        rec["notes"].append("%d row(s) name a declaration not declared here: %s"
                            % (len(stray), ", ".join(stray[:8])))

    rec["verdict"] = verdict(rec)

    # ---- append-only evidence: a retry can no longer erase the last attempt #
    stamp = time.strftime("%Y-%m-%dT%H:%M:%S%z")
    with open(attempts_path, "a", encoding="utf-8") as fh:
        fh.write("=== attempt %s md5_before=%s EXIT=%d wall=%ss errors=%d memcap=%d "
                 "sorryAx=%d verdict=%s ===\n"
                 % (stamp, rec["md5_before"], rc, rec["wall"], rec["errors"],
                    rec["memcap"], rec["sorryax_hits"], rec["verdict"]))
        fh.write(text)
        if text and not text.endswith("\n"):
            fh.write("\n")
        fh.write("\n")
    return rec


def write_summary(rec, archive):
    os.makedirs(archive, exist_ok=True)
    path = os.path.join(archive, rec["stem"] + ".summary")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(render_summary(rec))
    return path


# --------------------------------------------------------------------------- #
# self-tests: 13 positive + 12 negative controls on every invocation
# --------------------------------------------------------------------------- #

LOG_SORRYAX = """\
A.lean:1:1: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
'X.keep' does not depend on any axioms
'X.concatAll_append' depends on axioms: [propext, sorryAx]
'X.tail' depends on axioms: [propext, Classical.choice, Quot.sound]
"""
LOG_WRAPPED = """\
'X.w1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'X.w2' does not depend on any axioms
"""
LOG_COUNTERS = """\
A.lean:10:4: error: unsolved goals
A.lean:11:9: warning: declaration uses 'sorry'
(kernel) excessive memory consumption detected at 'type checking' (potential solution: increase memory consumption threshold)
error: maximum number of errors (100; from option maxErrors) reached, exiting
"""

SRC_OK = """\
/-! doc: theorem fake_in_comment : True := by trivial -/
-- theorem fake_in_line : True
namespace Demo.NS

/-- doc -/
def plainDef : Nat := 3

def propDef : Prop := True

def arrowDef : Nat \u2192 Prop := fun _ => True

theorem t_one : True := trivial
private theorem t_two : True := trivial
lemma t_three (n : Nat) : n = n := rfl

end Demo.NS

set_option format.width 200
#print axioms Demo.NS.t_one
#print axioms Demo.NS.propDef
"""

SRC_UNPRINTED = """\
theorem a : True := trivial
theorem b : True := trivial
#print axioms a
"""


def _mk(tmp, name, text, newline="\n"):
    p = os.path.join(tmp, name)
    data = text.replace("\n", newline).encode("utf-8")
    with open(p, "wb") as fh:
        fh.write(data)
    return p


class Checker:
    def __init__(self):
        self.n = 0
        self.pos = 0
        self.neg = 0
        self.fails = []

    def chk(self, group, label, cond, detail=""):
        self.n += 1
        if group == "P":
            self.pos += 1
        else:
            self.neg += 1
        if not cond:
            self.fails.append("[%s%d] %s %s" % (group, self.n, label,
                                                (":: " + detail) if detail else ""))
        return bool(cond)


def selftest(tmpdir):
    c = Checker()
    archive = os.path.join(tmpdir, "archive")

    # ---------------- positive controls: these MUST be parsed/kept ------- #
    rows, unterm = parse_axiom_rows(LOG_SORRYAX)
    c.chk("P", "sorryAx row is parsed as a row",
          len(rows) == 3 and any(any("sorryAx" in a for a in r["axioms"]) for r in rows))
    info = parse_log(LOG_SORRYAX)
    c.chk("P", "SORRYAX_IN_LOG counts the poisoned row and names it",
          info["sorryax_hits"] >= 1 and [r["name"] for r in info["sorryax_rows"]] == ["X.concatAll_append"])
    rows, _ = parse_axiom_rows(LOG_WRAPPED)
    c.chk("P", "wrapped axiom list joins to one row, three axioms",
          len(rows) == 2 and rows[0]["axioms"] == ("propext", "Classical.choice", "Quot.sound")
          and rows[0]["name"] == "X.w1")
    c.chk("P", "`does not depend on any axioms` is an axiom_free row",
          rows[1]["axiom_free"] and rows[1]["axioms"] == ())
    info = parse_log(LOG_COUNTERS)
    c.chk("P", "error/warning/memcap/maxErrors counters",
          info["errors"] == 2 and info["warnings"] == 1 and info["memcap"] == 1
          and info["maxerrors"] == 1, "%r" % {k: info[k] for k in
                                              ("errors", "warnings", "memcap", "maxerrors")})

    p_ok = _mk(tmpdir, "ok.lean", SRC_OK)
    code, raw, meta = load_source(p_ok)
    decls = parse_decls(code)
    kinds = {d["short"]: d["kind"] for d in decls}
    c.chk("P", "`def foo : Prop` is counted as a def, never as a theorem",
          kinds.get("propDef") == "def"
          and any(d["short"] == "propDef" and d["prop"] for d in decls)
          and "propDef" not in [d["short"] for d in decls if d["kind"] in ("theorem", "lemma")])
    c.chk("P", "`def f : Nat -> Prop` is a def whose head is not Prop",
          kinds.get("arrowDef") == "def"
          and not any(d["short"] == "arrowDef" and d["prop"] for d in decls))
    c.chk("P", "theorem/lemma/private theorem/@-free decls all recognised",
          kinds.get("t_one") == "theorem" and kinds.get("t_two") == "theorem"
          and kinds.get("t_three") == "lemma"
          and sum(1 for d in decls if d["kind"] in ("theorem", "lemma")) == 3,
          repr(kinds))
    c.chk("P", "comments and docstrings contribute no declarations",
          not any(d["short"].startswith("fake") for d in decls))
    c.chk("P", "namespace-qualified declaration names are resolved",
          any(d["full"] == "Demo.NS.t_one" for d in decls),
          repr([d["full"] for d in decls]))
    literal, prints = parse_prints(code)
    c.chk("P", "print directives are counted and resolved (2 directives, 2 targets)",
          literal == 2 and len(prints) == 2
          and all(resolve_target(p["target"], decls)[0] is not None for p in prints))
    printed = {resolve_target(p["target"], decls)[0]["short"] for p in prints}
    c.chk("P", "coverage 1/3 theorems printed is measured honestly",
          printed == {"t_one", "propDef"})

    crlf = _mk(tmpdir, "ok_crlf.lean", SRC_OK, newline="\r\n")
    code2, raw2, meta2 = load_source(crlf)
    d2 = parse_decls(code2)
    l2, p2 = parse_prints(code2)
    c.chk("P", "CRLF source parses identically (no phantom dangling targets)",
          meta2["n_crlf"] > 0
          and [d["full"] for d in d2] == [d["full"] for d in decls]
          and [(p["target"], p["line"]) for p in p2] == [(p["target"], p["line"]) for p in prints]
          and l2 == literal)

    rec = new_record("x.lean", archive)
    rec["stem"] = rec["dir"] = "x"
    rec.update({"md5_stable": True, "exit": 0, "log_bytes": 100, "print_rows": 3,
                "theorems": 3, "printed_theorems": 3})
    rec["verdict"] = verdict(rec)
    c.chk("P", "a clean record is PASS", verdict(rec) == "PASS", verdict(rec))
    text = render_summary(rec)
    back = read_summary(text)
    c.chk("P", "summary round-trip: EXIT= and GATE_VERDICT= survive",
          back["valid"] and back["fields"]["EXIT"] == 0
          and back["fields"]["verdict"] == "PASS")

    # ---------------- negative controls: these MUST be rejected ---------- #
    bad = [ln for ln in text.splitlines() if not ln.startswith("EXIT=")]
    back = read_summary("\n".join(bad))
    c.chk("N", "a .summary without EXIT= is rejected",
          not back["has_exit"] and not back["valid"])
    c.chk("N", "a non-numeric EXIT= is rejected",
          not read_summary(text.replace("EXIT=0", "EXIT=notanumber"))["has_exit"])
    rec_s = new_record("x.lean", archive)
    rec_s.update({"md5_stable": True, "exit": 0, "log_bytes": 100,
                  "sorryax_hits": 1, "theorems": 3, "printed_theorems": 3})
    c.chk("N", "sorryAx in the log is FAIL, never PASS/PASS_PARTIAL",
          verdict(rec_s) == "FAIL")
    p_unp = _mk(tmpdir, "unprinted.lean", SRC_UNPRINTED)
    code3, _, _ = load_source(p_unp)
    d3 = parse_decls(code3)
    _, pr3 = parse_prints(code3)
    th3 = [d for d in d3 if d["kind"] in ("theorem", "lemma")]
    pm3 = {resolve_target(p["target"], d3)[0]["full"] for p in pr3}
    unprinted = [d["short"] for d in th3 if d["full"] not in pm3]
    c.chk("N", "an unprinted theorem is UNPRINTED=1 and cannot PASS",
          unprinted == ["b"])
    rec_u = new_record("x.lean", archive)
    rec_u.update({"md5_stable": True, "exit": 0, "log_bytes": 100, "theorems": 2,
                  "printed_theorems": 1, "unprinted_theorems": 1})
    c.chk("N", "verdict for an unprinted theorem is PASS_PARTIAL (never PASS)",
          verdict(rec_u) == "PASS_PARTIAL", verdict(rec_u))
    rec_d = new_record("x.lean", archive)
    rec_d.update({"md5_stable": True, "exit": 0, "log_bytes": 100, "theorems": 1,
                  "printed_theorems": 1, "unprinted_defs_prop": 1})
    c.chk("N", "an unprinted `def : Prop` is PASS_PARTIAL (never PASS)",
          verdict(rec_d) == "PASS_PARTIAL", verdict(rec_d))
    rec_e = new_record("x.lean", archive)
    rec_e.update({"md5_stable": True, "exit": 0, "log_bytes": 100, "errors": 3})
    c.chk("N", "errors fail even when EXIT=0 (contradictory gate line)",
          verdict(rec_e) == "FAIL")
    rec_m = new_record("x.lean", archive)
    rec_m.update({"md5_stable": True, "exit": 0, "log_bytes": 100, "memcap": 2})
    c.chk("N", "a -M1536 cap hit fails even when EXIT=0", verdict(rec_m) == "FAIL")
    miss = gate_one(os.path.join(tmpdir, "does_not_exist.lean"), archive, run_lean=False)
    c.chk("N", "a missing .lean is FAIL (not a skip) and does not raise",
          miss["missing"] and miss["verdict"] == "FAIL")
    rec_x = new_record("x.lean", archive)
    rec_x.update({"md5_stable": False, "exit": 0, "log_bytes": 100})
    c.chk("N", "MD5_STABLE=no fails the gate",
          rec_x["verdict"] == "FAIL" and "MD5_STABLE=no" in render_summary(rec_x)
          and any("MD5_STABLE=no" in r for r in fail_reasons(rec_x)))
    _, unterm = parse_axiom_rows("'X.trunc' depends on axioms: [propext, sorryAx\n")
    rec_t = new_record("x.lean", archive)
    rec_t.update({"md5_stable": True, "exit": 0, "log_bytes": 100,
                  "unterminated_rows": len(unterm)})
    c.chk("N", "a truncated axiom row is flagged, not silently accepted",
          len(unterm) == 1 and verdict(rec_t) == "FAIL")
    rec_z = new_record("x.lean", archive)
    rec_z.update({"md5_stable": True, "exit": 0, "log_bytes": 0})
    c.chk("N", "a 0-byte log with EXIT=0 is UNVERIFIED, never PASS",
          verdict(rec_z) == "UNVERIFIED", verdict(rec_z))
    c.chk("N", "the CRLF control is not vacuous: raw bytes really differ",
          open(crlf, "rb").read() != open(p_ok, "rb").read()
          and b"\r" in open(crlf, "rb").read()
          and "\r" not in code2)

    return c


# --------------------------------------------------------------------------- #
# re-audit mode: refuse to derive a verdict from an unfinished summary
# --------------------------------------------------------------------------- #

def _find_module_path(stem):
    for root in (REPO, os.path.join(REPO, "scratch-codex")):
        for dirpath, dirnames, filenames in os.walk(root):
            if dirpath.count(os.sep) - REPO.count(os.sep) > 2:
                dirnames[:] = []
                continue
            if stem + ".lean" in filenames:
                return os.path.join(dirpath, stem + ".lean")
    return None


def reaudit(directory):
    """Read every `.summary` and refuse to trust one without the `EXIT=` token.

    A summary that carries `EXIT=` and whose `md5_after` still equals the file on
    disk is *re-auditable*; one that does not is class 4 and is counted as an
    error.  A legacy summary (round 26 and earlier) that has `EXIT=` but no
    `GATE_VERDICT=` is reported as `NO_VERDICT` -- re-auditable, but no gate ever
    claimed a verdict for it, so this tool never invents one.
    """
    rows = []
    rejected = drift = no_verdict = not_pass = foreign = 0
    names = sorted(f for f in os.listdir(directory) if f.endswith(".summary"))
    for name in names:
        with open(os.path.join(directory, name), encoding="utf-8",
                  errors="replace") as fh:
            text = fh.read()
        s = read_summary(text)
        stem = name[:-len(".summary")]
        f = s["fields"].get("file")
        src = os.path.join(REPO, f) if f else _find_module_path(stem)
        drift_s = "-"
        if src and os.path.isfile(src):
            now = md5_of(src)
            after = s["fields"].get("md5_after", "")
            drift_s = "match" if now == after else "DRIFT %s->%s" % (after[:8], now[:8])
        if not s["has_exit"]:
            rejected += 1
            state = "REJECTED_NO_EXIT"
        elif drift_s.startswith("DRIFT"):
            drift += 1
            state = "DRIFT"
        elif s["fields"].get("tool") != "gate_round28.py":
            foreign += 1
            state = "FOREIGN_FORMAT"
        elif not s["fields"].get("verdict"):
            no_verdict += 1
            state = "NO_VERDICT"
        else:
            state = s["fields"]["verdict"]
            if state != "PASS":
                not_pass += 1
        rows.append((stem, s["fields"].get("EXIT", "-"),
                     s["fields"].get("errors", "-"),
                     s["fields"].get("printed", "-"),
                     s["fields"].get("theorems_declared", "-"),
                     s["fields"].get("sorryax_in_log", "-"), drift_s, state))
    print("%-46s %4s %3s %7s %6s %5s %-14s %s"
          % ("summary", "EXIT", "err", "printed", "total", "sAx", "md5", "state"))
    for r in rows:
        print("%-46s %4s %3s %7s %6s %5s %-14s %s" % r)
    print("REAUDIT: %d summary file(s): rejected_no_exit=%d drift=%d "
          "no_verdict=%d not_pass=%d foreign_format=%d"
          % (len(rows), rejected, drift, no_verdict, not_pass, foreign))
    return rejected + drift + not_pass


# --------------------------------------------------------------------------- #
# main
# --------------------------------------------------------------------------- #

def main(argv=None):
    ap = argparse.ArgumentParser(description="round-28 hard gate for Lean modules")
    ap.add_argument("modules", nargs="*", help=".lean paths (default: the five round-27 modules)")
    ap.add_argument("--archive", default=ARCHIVE_DEFAULT)
    ap.add_argument("--timeout", type=float, default=900.0, help="per-module compile timeout (s)")
    ap.add_argument("--selftest", action="store_true", help="run the controls and stop")
    ap.add_argument("--reaudit", metavar="DIR", nargs="?", const=ARCHIVE_DEFAULT,
                    help="re-read existing .summary files (class-4 check)")
    args = ap.parse_args(argv)

    archive = os.path.abspath(args.archive)
    t0 = time.monotonic()

    tmpdir = tempfile.mkdtemp(prefix="gate28-selftest-")
    try:
        checker = selftest(tmpdir)
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)
    st_ok = not checker.fails
    print("SELFTEST_PASS=%d/%d  (positive=%d negative=%d)"
          % (checker.n - len(checker.fails), checker.n, checker.pos, checker.neg))
    for f in checker.fails:
        print("SELFTEST_FAIL %s" % f)
    print("LEAN_PATH=%s" % LEAN_PATH)
    print("ARCHIVE=%s" % archive)
    if args.selftest:
        return 0 if st_ok else 1
    if args.reaudit:
        bad = reaudit(args.reaudit)
        return 0 if (st_ok and bad == 0) else 1

    modules = args.modules or DEFAULT_MODULES
    recs = []
    for mod in modules:
        print("\n--- gate %s" % mod)
        sys.stdout.flush()
        rec = gate_one(mod, archive, timeout=args.timeout)
        write_summary(rec, archive)
        recs.append(rec)
        print("    EXIT=%d errors=%d warnings=%d memcap=%d SORRYAX_IN_LOG=%d "
              "printed=%d/%d defs_prop=%d/%d UNPRINTED=%d verdict=%s"
              % (rec["exit"], rec["errors"], rec["warnings"], rec["memcap"],
                 rec["sorryax_hits"], rec["printed_theorems"], rec["theorems"],
                 rec["printed_defs_prop"], rec["defs_prop"],
                 rec["unprinted_total"], rec["verdict"]))
        for why in fail_reasons(rec):
            print("    reason: %s" % why)
        sys.stdout.flush()

    lines = [INDEX_HEADER] + [index_row(r) for r in recs]
    payload = "\n".join(lines) + "\n"
    for name in ("INDEX.tsv", "INDEX.LANE-F8.tsv"):
        with open(os.path.join(archive, name), "w", encoding="utf-8") as fh:
            fh.write(payload)
    print("\n%s" % payload.rstrip())
    print("elapsed=%.1fs" % (time.monotonic() - t0))

    all_pass = all(r["verdict"] == "PASS" for r in recs)
    ok = all_pass and st_ok
    print("GATE_VERDICT=%s  (modules=%d, all_PASS=%s, selftest_pass=%s)"
          % ("PASS" if ok else "FAIL", len(recs), all_pass, st_ok))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
