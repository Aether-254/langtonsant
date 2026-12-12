#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
gate_round29.py -- the round-29 hard gate for Lean 4 frontier modules.

LANE=F8, round 29.  Round 28 exposed three defect classes that were still
structurally possible.  This gate makes each one impossible to walk through:

  class P (private coverage hole)
      A `private theorem` / `private lemma` is NOT addressable by
      `#print axioms`; Lean answers `unknownIdentifier` for the mangled name
      `_private.<module>.<n>.<name>` and for the guillemet form.  Such a helper
      can never be audited.  The tool counts every private theorem/lemma,
      emits `PRIVATE_DECLS=<n>`, and the verdict becomes
      `REJECTED_PRIVATE_DECL` when n > 0.

  class S (stale summary / trap)
      A `.summary` whose recorded md5 (or recorded source line count) does not
      match the source beside it is NOT a gate record.  It is the failure
      record of a revision that no longer exists.  `STALE_SUMMARY` is computed
      from the bytes, and `--fix-move` renames such a file to
      `<base>.STALE.<UTC>.summary` without deleting or editing a byte.

  class T (stale self-test)
      A self-test that asserts an artifact's md5 or byte/line count stops
      being a test as soon as the artifact moves.  `SELFTEST_ENCODES_ARTIFACT`
      reports such assertions instead of letting them fail forever.

Carried forward unchanged from gate_round28.py: log-not-source `sorryAx`
detection, the class-8 recovery control, `REJECTED_NO_EXIT`, `DRIFT`,
`UNPRINTED`, `FOREIGN_FORMAT`, `REJECTED_PRIVATE_DECL`, and both
`INDEX.tsv` and `INDEX.LANE-F8.tsv`.

Read-only with respect to the repository by default.  The only writes are:
  * the compile log, `.olean`, `.attempts.log`, `.summary`, and INDEX files
    inside `--archive` (default `/tmp/gate29-archive`), and
  * `<base>.STALE.<UTC>.summary` renames when `--fix-move` is explicitly given.
No `.lean` source is ever opened for writing, no `lake build`, no network.

Usage
-----
  python3 scripts/gate_round29.py --selftest
  python3 scripts/gate_round29.py --module scratch-codex/persist-b/S99StaircaseNetXWitness.lean
  python3 scripts/gate_round29.py --modules a.lean b.lean c.lean --archive /tmp/g
  python3 scripts/gate_round29.py --stale research/gate-logs-2026-12-10-round28
  python3 scripts/gate_round29.py --stale DIR --fix-move
  python3 scripts/gate_round29.py --reaudit DIR
  python3 scripts/gate_round29.py --selftest-audit scripts/some_selftest.py

Exit code 0 only when every module is PASS, all self-tests pass, and the
tool's own AST audit is clean.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import os
import re
import subprocess
import sys
import tempfile
import time

# --------------------------------------------------------------------------- #
# constants
# --------------------------------------------------------------------------- #

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ARCHIVE_DEFAULT = "/tmp/gate29-archive"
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
    "scratch-codex/persist-b/S96PrunerSurvivorCompleteness.lean",
    "scratch-codex/persist-b/S97RankParityBPlusTwoFour.lean",
    "scratch-codex/persist-b/S98BotOccupiedWordCharacterization.lean",
    "scratch-codex/persist-b/S99StaircaseNetXWitness.lean",
    "scratch-codex/persist-a-width/A295CutFreenessWidthStructure.lean",
    "scratch-codex/persist-c/Round138RankOneEvenSeparationGate.lean",
    "scratch-codex/persist-d/CaseI92SeventeenthFamilyWitness.lean",
]

VERDICTS = (
    "PASS",
    "PASS_PARTIAL",
    "FAIL",
    "UNVERIFIED",
    "REJECTED_PRIVATE_DECL",
    "REJECTED_FORBIDDEN_SOURCE",
    "REJECTED_CUSTOM_AXIOM",
    "STALE_SUMMARY",
    "REJECTED_NO_EXIT",
    "FOREIGN_FORMAT",
    "NO_VERDICT",
)

FORBIDDEN_SOURCE_TOKENS = (
    "sorryAx", "Lean.ofReduceBool", "native_decide", "implemented_by",
)

# These five tokens are the only spawn/network/write modules the AST audit
# looks for.  They occur below only in this table and in strings; the audit
# counts CALLS, not mentions.
AUDIT_TOKENS = ("subprocess", "socket", "urllib", "requests", "shutil")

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
    """Blank comments / strings / char literals, keeping every offset/newline.

    `raw` must already have had `\\r` replaced by a space (see `load_source`);
    that keeps line numbers and offsets true on CRLF files.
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
        if t.startswith("\u2200") or t.startswith("forall"):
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
            if rest.startswith("\u2192"):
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
    """One row per declaration, with Lean's wrapped axiom lists joined."""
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
    if need(rec, "forbidden_code") > 0:
        return "REJECTED_FORBIDDEN_SOURCE"
    if need(rec, "sorry_tokens") > 0:
        return "REJECTED_FORBIDDEN_SOURCE"
    if need(rec, "axiom_source") > 0:
        return "REJECTED_CUSTOM_AXIOM"
    if need(rec, "log_bytes") <= 0:
        return "UNVERIFIED"
    if need(rec, "private_decls") > 0:
        return "REJECTED_PRIVATE_DECL"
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
        out.append("SORRYAX_IN_LOG=%d: error recovery synthesised sorryAx in: %s" % (
            need(rec, "sorryax_hits"),
            ", ".join(rec.get("sorryax_names", [])) or "(unnamed)"))
    if need(rec, "unterminated_rows") > 0:
        out.append("%d unterminated axiom row(s) (truncated log)" % need(rec, "unterminated_rows"))
    if need(rec, "unbacked") > 0:
        out.append("%d print target(s) emitted no axiom row (gate row missing)" % need(rec, "unbacked"))
    if need(rec, "forbidden_code") > 0:
        out.append("FORBIDDEN_CODE=%d: native_decide / sorryAx / Lean.ofReduceBool / implemented_by in code"
                   % need(rec, "forbidden_code"))
    if need(rec, "sorry_tokens") > 0:
        out.append("SORRY_TOKEN=%d in code (a source-level sorry is never auditable)"
                   % need(rec, "sorry_tokens"))
    if need(rec, "axiom_source") > 0:
        out.append("CUSTOM_AXIOM=%d: a source-declared axiom is outside the trust policy"
                   % need(rec, "axiom_source"))
    if need(rec, "log_bytes") <= 0 and not rec.get("missing"):
        out.append("log is 0 bytes: nothing witnesses the build")
    if need(rec, "private_decls") > 0:
        out.append("PRIVATE_DECLS=%d: private theorem/lemma cannot be addressed by #print axioms: %s"
                   % (need(rec, "private_decls"),
                      ", ".join(rec.get("private_names", [])) or "(unnamed)"))
    if need(rec, "unprinted_theorems") > 0:
        out.append("UNPRINTED theorems=%d: %s" % (
            need(rec, "unprinted_theorems"), ", ".join(rec.get("unprinted_theorem_names", []))))
    if need(rec, "unprinted_defs_prop") > 0:
        out.append("UNPRINTED def:Prop=%d (open obligation with no axiom row): %s" % (
            need(rec, "unprinted_defs_prop"), ", ".join(rec.get("unprinted_def_names", []))))
    return out


# --------------------------------------------------------------------------- #
# summary rendering / reading
# --------------------------------------------------------------------------- #

SUMMARY_KEYS = {
    "tool": r"^GATE_TOOL=(\S+)$",
    "md5_before": r"(?i:\bmd5_before)=([0-9a-fA-F]{8,32})",
    "md5_after": r"(?i:\bmd5_after)=([0-9a-fA-F]{8,32})",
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
    "private_decls": r"PRIVATE_DECLS=(\d+)",
    "verdict": r"GATE_VERDICT=(\w+)",
    "file": r"(?i:^file)=(\S+)$",
    "log_bytes": r"log_bytes=(\d+)",
}
EXIT_ANCHORED = re.compile(r"^EXIT=(-?\d+)\b", re.M)


def render_summary(rec):
    L = []
    L.append("=== %s (%s) ===" % (rec.get("stem"), rec.get("dir") or "."))
    L.append("GATE_TOOL=gate_round29.py")
    L.append("file=%s" % rec.get("rel", ""))
    L.append("md5_before=%s md5_after=%s" % (rec.get("md5_before", "-"),
                                             rec.get("md5_after", "-")))
    L.append("stable=%s" % ("yes" if rec.get("md5_stable") else "no"))
    L.append("MD5_STABLE=%s" % ("yes" if rec.get("md5_stable") else "no"))
    L.append("EXIT=%d" % need(rec, "exit", -1))
    L.append("log_bytes=%d log_lines=%d" % (need(rec, "log_bytes"),
                                            need(rec, "log_lines")))
    L.append("lines=%d bytes=%d crlf=%d bom=%s" % (
        need(rec, "src_lines"), need(rec, "src_bytes"),
        need(rec, "src_crlf"), "yes" if rec.get("src_bom") else "no"))
    L.append("errors=%d warnings=%d memcap=%d maxerrors=%d" % (
        need(rec, "errors"), need(rec, "warnings"),
        need(rec, "memcap"), need(rec, "maxerrors")))
    L.append("forbidden_source=%d forbidden_code=%d" % (
        need(rec, "forbidden_source"), need(rec, "forbidden_code")))
    L.append("SORRYAX_IN_LOG=%d sorryax_declarations=%d" % (
        need(rec, "sorryax_hits"), need(rec, "sorryax_rows")))
    L.append("sorries_in_source=%d sorry_tokens_in_source=%d custom_axioms_in_source=%d" % (
        need(rec, "sorry_source"), need(rec, "sorry_tokens"),
        need(rec, "axiom_source")))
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
    L.append("PRIVATE_DECLS=%d private_theorems=%d private_lemmas=%d private_printed=%d" % (
        need(rec, "private_decls"), need(rec, "private_theorems"),
        need(rec, "private_lemmas"), need(rec, "private_theorems_printed")))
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
    L.append("private_names=%s" % (",".join(rec.get("private_names", [])) or "-"))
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


INDEX_HEADER = ("#file\tmd5_before\tmd5_after\texit\terrors\tprinted/total"
                "\tdefs_prop/sorryAx\tprivate\tverdict")


def index_row(rec):
    return "\t".join([
        rec.get("rel", rec.get("path_arg", "")),
        rec.get("md5_before", "-"),
        rec.get("md5_after", "-"),
        str(need(rec, "exit", -1)),
        str(need(rec, "errors")),
        "%d/%d" % (need(rec, "printed_theorems"), need(rec, "theorems")),
        "%d/%d" % (need(rec, "printed_defs_prop"), need(rec, "defs_prop")),
        str(need(rec, "private_decls")),
        "GATE_VERDICT=%s" % rec.get("verdict", "FAIL"),
    ])


# --------------------------------------------------------------------------- #
# stale summary detection (class S)
# --------------------------------------------------------------------------- #

def md5_of(path):
    h = hashlib.md5()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _summary_file_field(text):
    m = re.search(r"(?im)^\s*(?:file|FILE)\s*=\s*(\S+)\s*$", text)
    return m.group(1).strip() if m else None


def _summary_md5(text):
    for key in ("md5_after", "MD5_AFTER", "md5_before", "MD5_BEFORE",
                "md5", "MD5"):
        m = re.search(r"(?i)\b" + re.escape(key) + r"\s*=\s*([0-9a-fA-F]{8,32})", text)
        if m:
            return m.group(1)
    return None


def _summary_lines(text):
    m = re.search(r"(?im)^\s*(?:lines|LINES)\s*=\s*(\d+)", text)
    return int(m.group(1)) if m else None


def _find_source_for_stem(stem):
    """Best-effort source resolver for a summary stem or recorded basename."""
    if stem.endswith(".lean"):
        candidate = stem
    else:
        candidate = stem + ".lean"
    # absolute / repo-relative / archive-relative paths first
    for base in (REPO, os.getcwd()):
        p = candidate if os.path.isabs(candidate) else os.path.join(base, candidate)
        if os.path.isfile(p):
            return os.path.abspath(p)
    # then a bounded walk over the repo
    wanted = os.path.basename(candidate)
    for root in (REPO, os.path.join(REPO, "scratch-codex")):
        for dirpath, dirnames, filenames in os.walk(root):
            if dirpath.count(os.sep) - REPO.count(os.sep) > 3:
                dirnames[:] = []
                continue
            if wanted in filenames:
                return os.path.join(dirpath, wanted)
    return None


def resolve_summary_source(summary_path, text):
    f = _summary_file_field(text)
    if f:
        if os.path.isabs(f) and os.path.isfile(f):
            return os.path.abspath(f)
        for base in (REPO, os.path.dirname(os.path.abspath(summary_path))):
            p = os.path.join(base, f)
            if os.path.isfile(p):
                return os.path.abspath(p)
        found = _find_source_for_stem(os.path.basename(f))
        if found:
            return found
    stem = os.path.basename(summary_path)
    if stem.endswith(".summary"):
        stem = stem[:-len(".summary")]
    if stem.endswith(".lean"):
        return _find_source_for_stem(stem)
    return _find_source_for_stem(stem)


def stale_status(summary_path):
    """Classify a .summary by recorded md5 and recorded source line count."""
    with open(summary_path, encoding="utf-8", errors="replace") as fh:
        text = fh.read()
    src = resolve_summary_source(summary_path, text)
    rec_md5 = _summary_md5(text)
    rec_lines = _summary_lines(text)
    out = {
        "path": summary_path,
        "source": src,
        "recorded_md5": rec_md5 or "-",
        "actual_md5": "-",
        "recorded_lines": rec_lines if rec_lines is not None else "-",
        "actual_lines": "-",
        "drift": "-",
        "state": "NO_RECORD",
        "reasons": [],
    }
    if src is None or not os.path.isfile(src):
        out["state"] = "NO_SOURCE"
        out["reasons"].append("source not found")
        return out
    actual_md5 = md5_of(src)
    out["actual_md5"] = actual_md5
    _, _, meta = load_source(src)
    actual_lines = meta["lines"]
    out["actual_lines"] = actual_lines
    stale = False
    if rec_md5:
        r = rec_md5.lower()
        a = actual_md5.lower()
        matched = (r == a) if len(r) >= 32 else a.startswith(r)
        if not matched:
            stale = True
            out["drift"] = "DRIFT %s->%s" % (rec_md5, actual_md5)
            out["reasons"].append("md5 %s != %s" % (rec_md5, actual_md5))
    if rec_lines is not None and rec_lines != actual_lines:
        stale = True
        out["reasons"].append("lines %d != %d" % (rec_lines, actual_lines))
    if stale:
        out["state"] = "STALE_SUMMARY"
    elif rec_md5 or rec_lines is not None:
        out["state"] = "OK"
    return out


def move_stale_summary(summary_path, stamp=None, quiet=False):
    """Rename one stale summary; never delete, never edit bytes."""
    stamp = stamp or time.strftime("%Y%m%dT%H%M%SZ", time.gmtime())
    base = os.path.basename(summary_path)
    if base.endswith(".summary"):
        base = base[:-len(".summary")]
    dest = os.path.join(os.path.dirname(summary_path),
                        "%s.STALE.%s.summary" % (base, stamp))
    n = 1
    while os.path.exists(dest):
        dest = os.path.join(os.path.dirname(summary_path),
                            "%s.STALE.%s.%d.summary" % (base, stamp, n))
        n += 1
    before = md5_of(summary_path)
    os.rename(summary_path, dest)
    after = md5_of(dest)
    if not quiet:
        print("MOVED %s -> %s BYTES_PRESERVED=%s"
              % (summary_path, dest, "yes" if before == after else "NO"))
    return dest


def classify_summary(summary_path):
    with open(summary_path, encoding="utf-8", errors="replace") as fh:
        text = fh.read()
    s = read_summary(text)
    st = stale_status(summary_path)
    if st["state"] == "STALE_SUMMARY":
        state = "STALE_SUMMARY"
    elif not s["has_exit"]:
        state = "REJECTED_NO_EXIT"
    elif s["fields"].get("tool") != "gate_round29.py":
        state = "FOREIGN_FORMAT"
    elif not s["fields"].get("verdict"):
        state = "NO_VERDICT"
    else:
        state = s["fields"]["verdict"]
    return s, st, state


# --------------------------------------------------------------------------- #
# AST audit: the file's own spawn/network/write calls, and stale self-tests
# --------------------------------------------------------------------------- #

def _call_root(node):
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Attribute):
        return _call_root(node.value)
    return None


def _enclosing_function(tree, lineno):
    best = None
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            end = getattr(node, "end_lineno", node.lineno)
            if node.lineno <= lineno <= end:
                if best is None or node.lineno > best[0]:
                    best = (node.lineno, node.name)
    return best[1] if best else "<module>"


def ast_call_audit(path):
    """Count calls whose root is subprocess/socket/urllib/requests/shutil."""
    with open(path, encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=path)
    calls = {tok: [] for tok in AUDIT_TOKENS}
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        root = _call_root(node.func)
        if root in calls:
            calls[root].append({
                "line": node.lineno,
                "func": ast.get_source_segment(src, node.func) or root,
                "enclosing": _enclosing_function(tree, node.lineno),
            })
    sanctioned = [c for c in calls["subprocess"]
                  if c["func"].startswith("subprocess.run")
                  and c["enclosing"] == "gate_one"]
    outside = sum(len(v) for k, v in calls.items() if k != "subprocess")
    outside += len(calls["subprocess"]) - len(sanctioned)
    return {
        "calls": calls,
        "sanctioned": len(sanctioned),
        "outside": outside,
        "ok": len(sanctioned) == 1 and outside == 0,
    }


def selftest_artifact_refs(src, filename="<selftest>"):
    """Find md5/byte/line assertions that encode a moved artifact.

    This is source-level detection, not execution: a 32-hex literal, an
    md5-looking string compared in a test, or an integer >= 100 compared in a
    segment mentioning bytes/size/lines is a stale-artifact hazard.
    """
    refs = []
    try:
        tree = ast.parse(src, filename=filename)
    except SyntaxError as exc:
        return [{"line": exc.lineno or 0, "kind": "syntax_error", "text": str(exc)}]
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            v = node.value.strip()
            if re.fullmatch(r"[0-9a-fA-F]{32}", v):
                refs.append({"line": node.lineno, "kind": "md5_literal",
                             "text": v})
        if isinstance(node, ast.Compare):
            seg = ast.get_source_segment(src, node) or ""
            low = seg.lower()
            for comparator in [node.left] + node.comparators:
                if not isinstance(comparator, ast.Constant):
                    continue
                val = comparator.value
                if isinstance(val, str) and re.fullmatch(r"[0-9a-fA-F]{8,32}", val.strip()):
                    if "md5" in low:
                        refs.append({"line": node.lineno, "kind": "md5_compare",
                                     "text": seg[:120]})
                if isinstance(val, int) and val >= 100:
                    if re.search(r"\b(?:n_)?bytes?\b|\bsize\b|\bmd5\b|\blines?\b", low):
                        refs.append({"line": node.lineno, "kind": "count_compare",
                                     "text": seg[:120]})
    return refs


def audit_own_selftest(path):
    """Scan only the `selftest` function so fixture strings cannot self-flag."""
    with open(path, encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=path)
    fn = None
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name == "selftest":
            fn = node
            break
    if fn is None:
        return [{"line": 0, "kind": "missing_selftest", "text": "no selftest function"}]
    seg = ast.get_source_segment(src, fn) or ""
    return selftest_artifact_refs(seg, filename=path + ":selftest")

# --------------------------------------------------------------------------- #
# the gate itself
# --------------------------------------------------------------------------- #

def new_record(path_arg, archive):
    return {
        "path_arg": path_arg, "rel": path_arg,
        "missing": False, "md5_before": "-", "md5_after": "-",
        "md5_stable": False, "exit": -1,
        "log_bytes": 0, "log_lines": 0,
        "src_lines": 0, "src_bytes": 0, "src_crlf": 0, "src_bom": False,
        "errors": 0, "warnings": 0, "memcap": 0, "maxerrors": 0,
        "forbidden_source": 0, "forbidden_code": 0,
        "sorry_source": 0, "sorry_tokens": 0, "axiom_source": 0,
        "sorryax_hits": 0, "sorryax_rows": 0, "sorryax_names": [],
        "rows": [], "unterminated": [], "unterminated_rows": 0,
        "axiom_free": 0, "print_rows": 0,
        "theorems": 0, "printed_theorems": 0, "unprinted_theorems": 0,
        "unprinted_theorem_names": [], "private_decls": 0,
        "private_theorems": 0, "private_lemmas": 0, "private_names": [],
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

    private = [d for d in theorems if d["private"]]
    rec["private_decls"] = len(private)
    rec["private_theorems"] = sum(1 for d in private if d["kind"] == "theorem")
    rec["private_lemmas"] = sum(1 for d in private if d["kind"] == "lemma")
    rec["private_names"] = sorted(d["short"] for d in private)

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
        rec["notes"].append("%d unresolved print target(s) counted as unprinted"
                            % len(unresolved))

    # forbidden tokens, split: code view vs comments/prose.
    rec["forbidden_source"] = sum(raw.count(t) for t in FORBIDDEN_SOURCE_TOKENS)
    rec["forbidden_code"] = sum(code.count(t) for t in FORBIDDEN_SOURCE_TOKENS)
    rec["axiom_source"] = len(re.findall(
        r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?axiom\b", code))
    rec["sorry_source"] = len(re.findall(
        r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?sorry\b", code))
    rec["sorry_tokens"] = len(re.findall(r"\bsorry\b", code))
    if rec["sorry_source"] or rec["sorry_tokens"] or rec["axiom_source"]:
        rec["notes"].append("source declares `sorry` (%d decl, %d tokens) / `axiom` (%d) in code"
                            % (rec["sorry_source"], rec["sorry_tokens"],
                               rec["axiom_source"]))
    if rec["private_decls"]:
        rec["notes"].append("private theorem/lemma declarations are permanently "
                            "unaddressable by #print axioms: %s"
                            % ", ".join(rec["private_names"]))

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
    rec["exit"] = rc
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
        fh.write("=== attempt %s md5_before=%s EXIT=%d errors=%d memcap=%d "
                 "sorryAx=%d private=%d verdict=%s ===\n"
                 % (stamp, rec["md5_before"], rc, rec["errors"],
                    rec["memcap"], rec["sorryax_hits"], rec["private_decls"],
                    rec["verdict"]))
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
# self-tests: fixtures in /tmp, never in the repository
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

SRC_CLEAN = """\
/-! doc: theorem fake_in_comment : True := by trivial -/
-- theorem fake_in_line : True
namespace Demo.NS

/-- doc -/
def plainDef : Nat := 3

def propDef : Prop := True

def arrowDef : Nat \u2192 Prop := fun _ => True

theorem t_one : True := trivial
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

SRC_PRIVATE = """\
namespace Demo.Priv
private theorem hidden_theorem : True := trivial
private lemma hidden_lemma : True := trivial
theorem visible : True := trivial
end Demo.Priv
#print axioms Demo.Priv.visible
"""

SRC_NATIVE = """\
theorem uses_native : True := by native_decide
"""

SRC_AXIOM = """\
axiom bad : False
theorem t : True := trivial
"""

SRC_DEFONLY = """\
def fakeTheorem : Prop := True
"""

SRC_STALE_SELFTEST = """\
def test_artifact():
    assert md5_of(p) == "0b34fae7"
    assert n_bytes == 17414
    assert lines == 339
"""

SRC_CLASS8 = """\
/- class-8 control: source has no sorry token -/
-- the tactic fails and Lean recovers with sorryAx
theorem demo_recovers : (1 : Nat) = 2 := by
  rw [Nat.add_comm]

#print axioms demo_recovers
"""
LOG_CLASS8 = """\
DemoSorryAx.lean:2:6: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  ?n + ?m
in the target expression
  1 = 2

\u22a2 1 = 2
'demo_recovers' depends on axioms: [sorryAx]
"""


def _mk(tmp, name, text, newline="\n"):
    p = os.path.join(tmp, name)
    data = text.replace("\n", newline).encode("utf-8")
    with open(p, "wb") as fh:
        fh.write(data)
    return p


def _write_text(path, text):
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(text)
    return path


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
          info["sorryax_hits"] >= 1
          and [r["name"] for r in info["sorryax_rows"]] == ["X.concatAll_append"])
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

    p_ok = _mk(tmpdir, "ok.lean", SRC_CLEAN)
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

    p_priv = _mk(tmpdir, "priv.lean", SRC_PRIVATE)
    code_priv, _, _ = load_source(p_priv)
    d_priv = parse_decls(code_priv)
    privs = [d for d in d_priv if d["kind"] in ("theorem", "lemma") and d["private"]]
    c.chk("P", "private theorem and private lemma are both recognised and counted",
          len(privs) == 2
          and sorted(d["short"] for d in privs) == ["hidden_lemma", "hidden_theorem"]
          and sum(1 for d in privs if d["kind"] == "theorem") == 1
          and sum(1 for d in privs if d["kind"] == "lemma") == 1,
          repr([(d["short"], d["kind"], d["private"]) for d in d_priv]))
    c.chk("P", "theorem/lemma declarations are recognised",
          kinds.get("t_one") == "theorem" and kinds.get("t_three") == "lemma"
          and sum(1 for d in decls if d["kind"] in ("theorem", "lemma")) == 2,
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
    c.chk("P", "coverage 1/2 theorems printed is measured honestly",
          printed == {"t_one", "propDef"})

    crlf = _mk(tmpdir, "ok_crlf.lean", SRC_CLEAN, newline="\r\n")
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
    rec.update({"md5_stable": True, "exit": 0, "log_bytes": 100, "print_rows": 2,
                "theorems": 2, "printed_theorems": 2})
    rec["verdict"] = verdict(rec)
    c.chk("P", "a clean record is PASS", verdict(rec) == "PASS", verdict(rec))
    text = render_summary(rec)
    back = read_summary(text)
    c.chk("P", "summary round-trip: EXIT= and GATE_VERDICT= survive",
          back["valid"] and back["fields"]["EXIT"] == 0
          and back["fields"]["verdict"] == "PASS")

    rec_priv = new_record("x.lean", archive)
    rec_priv["stem"] = rec_priv["dir"] = "x"
    rec_priv.update({"md5_stable": True, "exit": 0, "log_bytes": 100,
                     "theorems": 3, "printed_theorems": 1,
                     "private_decls": 2, "private_theorems": 1,
                     "private_lemmas": 1,
                     "private_names": ["hidden_lemma", "hidden_theorem"]})
    rec_priv["verdict"] = verdict(rec_priv)
    txt_priv = render_summary(rec_priv)
    c.chk("P", "PRIVATE_DECLS=2 is emitted with both names",
          "PRIVATE_DECLS=2" in txt_priv
          and "hidden_lemma" in txt_priv and "hidden_theorem" in txt_priv,
          txt_priv)

    s1 = render_summary(rec)
    s2 = render_summary(rec)
    c.chk("P", "render_summary is deterministic (no wall clock in the report)",
          s1 == s2 and index_row(rec) == index_row(rec))

    # ---------------- stale-summary class S controls -------------------- #
    p_src = _mk(tmpdir, "StaleSrc.lean", SRC_CLEAN)
    real_md5 = md5_of(p_src)
    _, _, meta_src = load_source(p_src)
    real_lines = meta_src["lines"]
    sum_ok = os.path.join(tmpdir, "StaleSrc.lean.summary")
    _write_text(sum_ok, "GATE_TOOL=gate_round29.py\nfile=StaleSrc.lean\n"
                        "md5_after=%s\nEXIT=0\nlines=%d\nGATE_VERDICT=PASS\n"
                        % (real_md5, real_lines))
    st_ok = stale_status(sum_ok)
    c.chk("P", "a summary with matching md5 and lines is OK, not STALE_SUMMARY",
          st_ok["state"] == "OK", repr(st_ok))
    sum_md5 = os.path.join(tmpdir, "BadMd5.lean.summary")
    _write_text(sum_md5, "GATE_TOOL=gate_round29.py\nfile=StaleSrc.lean\n"
                         "md5_after=%s\nEXIT=0\nlines=%d\nGATE_VERDICT=PASS\n"
                         % ("0" * 32, real_lines))
    st_md5 = stale_status(sum_md5)
    c.chk("P", "a wrong recorded md5 is detected as STALE_SUMMARY",
          st_md5["state"] == "STALE_SUMMARY"
          and any("md5" in r for r in st_md5["reasons"]), repr(st_md5))
    sum_lines = os.path.join(tmpdir, "BadLines.lean.summary")
    _write_text(sum_lines, "GATE_TOOL=gate_round29.py\nfile=StaleSrc.lean\n"
                           "md5_after=%s\nEXIT=0\nlines=%d\nGATE_VERDICT=PASS\n"
                           % (real_md5, real_lines + 1))
    st_lines = stale_status(sum_lines)
    c.chk("P", "a wrong recorded line count is detected as STALE_SUMMARY",
          st_lines["state"] == "STALE_SUMMARY"
          and any("lines" in r for r in st_lines["reasons"]), repr(st_lines))

    before_bytes = open(sum_md5, "rb").read()
    moved = move_stale_summary(sum_md5, stamp="20261210T000000Z", quiet=True)
    after_bytes = open(moved, "rb").read()
    c.chk("P", "--fix-move renames to <base>.STALE.<UTC>.summary and preserves bytes",
          os.path.basename(moved) == "BadMd5.lean.STALE.20261210T000000Z.summary"
          and not os.path.exists(sum_md5)
          and before_bytes == after_bytes, moved)

    refs = selftest_artifact_refs(SRC_STALE_SELFTEST)
    c.chk("P", "selftest artifact detector finds md5 and count assertions",
          len(refs) >= 3
          and any(r["kind"] == "md5_compare" for r in refs)
          and any(r["kind"] == "count_compare" for r in refs), repr(refs))
    own_refs = audit_own_selftest(__file__)
    c.chk("P", "this tool's own selftest encodes no md5/byte/line artifact",
          len(own_refs) == 0, repr(own_refs))

    audit = ast_call_audit(__file__)
    c.chk("P", "AST audit: one sanctioned subprocess.run, zero socket/urllib/requests/shutil calls",
          audit["ok"] and audit["sanctioned"] == 1 and audit["outside"] == 0
          and all(len(audit["calls"][t]) == 0 for t in ("socket", "urllib", "requests", "shutil")),
          repr({k: len(v) for k, v in audit["calls"].items()}))

    # ---------------- negative controls: these MUST be rejected ---------- #
    bad = [ln for ln in text.splitlines() if not ln.startswith("EXIT=")]
    back = read_summary("\n".join(bad))
    c.chk("N", "a .summary without EXIT= is rejected",
          not back["has_exit"] and not back["valid"])
    c.chk("N", "a non-numeric EXIT= is rejected",
          not read_summary(text.replace("EXIT=0", "EXIT=notanumber"))["has_exit"])

    rec_s = new_record("x.lean", archive)
    rec_s.update({"md5_stable": True, "exit": 0, "log_bytes": 100,
                  "sorryax_hits": 1, "sorryax_names": ["X.concatAll_append"],
                  "theorems": 3, "printed_theorems": 3})
    rec_s["verdict"] = verdict(rec_s)
    c.chk("N", "sorryAx in the log is FAIL, never PASS/PASS_PARTIAL",
          rec_s["verdict"] == "FAIL"
          and any("X.concatAll_append" in r for r in fail_reasons(rec_s)))

    p_unp = _mk(tmpdir, "unprinted.lean", SRC_UNPRINTED)
    code3, _, _ = load_source(p_unp)
    d3 = parse_decls(code3)
    _, pr3 = parse_prints(code3)
    th3 = [d for d in d3 if d["kind"] in ("theorem", "lemma")]
    pm3 = {resolve_target(p["target"], d3)[0]["full"] for p in pr3}
    unprinted = [d["short"] for d in th3 if d["full"] not in pm3]
    c.chk("N", "an unprinted theorem is UNPRINTED=1",
          unprinted == ["b"])
    rec_u = new_record("x.lean", archive)
    rec_u.update({"md5_stable": True, "exit": 0, "log_bytes": 100, "theorems": 2,
                  "printed_theorems": 1, "unprinted_theorems": 1})
    rec_u["verdict"] = verdict(rec_u)
    c.chk("N", "verdict for an unprinted theorem is PASS_PARTIAL (never PASS)",
          rec_u["verdict"] == "PASS_PARTIAL", rec_u["verdict"])
    rec_d = new_record("x.lean", archive)
    rec_d.update({"md5_stable": True, "exit": 0, "log_bytes": 100, "theorems": 1,
                  "printed_theorems": 1, "unprinted_defs_prop": 1})
    rec_d["verdict"] = verdict(rec_d)
    c.chk("N", "an unprinted `def : Prop` is PASS_PARTIAL (never PASS)",
          rec_d["verdict"] == "PASS_PARTIAL", rec_d["verdict"])
    rec_e = new_record("x.lean", archive)
    rec_e.update({"md5_stable": True, "exit": 0, "log_bytes": 100, "errors": 3})
    rec_e["verdict"] = verdict(rec_e)
    c.chk("N", "errors fail even when EXIT=0 (contradictory gate line)",
          rec_e["verdict"] == "FAIL")
    rec_m = new_record("x.lean", archive)
    rec_m.update({"md5_stable": True, "exit": 0, "log_bytes": 100, "memcap": 2})
    rec_m["verdict"] = verdict(rec_m)
    c.chk("N", "a -M1536 cap hit fails even when EXIT=0", rec_m["verdict"] == "FAIL")
    miss = gate_one(os.path.join(tmpdir, "does_not_exist.lean"), archive, run_lean=False)
    c.chk("N", "a missing .lean is FAIL (not a skip) and does not raise",
          miss["missing"] and miss["verdict"] == "FAIL")
    rec_x = new_record("x.lean", archive)
    rec_x.update({"md5_stable": False, "exit": 0, "log_bytes": 100})
    rec_x["verdict"] = verdict(rec_x)
    c.chk("N", "MD5_STABLE=no fails the gate",
          rec_x["verdict"] == "FAIL" and "MD5_STABLE=no" in render_summary(rec_x)
          and any("MD5_STABLE=no" in r for r in fail_reasons(rec_x)))
    _, unterm = parse_axiom_rows("'X.trunc' depends on axioms: [propext, sorryAx\n")
    rec_t = new_record("x.lean", archive)
    rec_t.update({"md5_stable": True, "exit": 0, "log_bytes": 100,
                  "unterminated_rows": len(unterm)})
    rec_t["verdict"] = verdict(rec_t)
    c.chk("N", "a truncated axiom row is flagged, not silently accepted",
          len(unterm) == 1 and rec_t["verdict"] == "FAIL")
    rec_ub = new_record("x.lean", archive)
    rec_ub.update({"md5_stable": True, "exit": 0, "log_bytes": 100,
                   "unbacked": 1})
    rec_ub["verdict"] = verdict(rec_ub)
    c.chk("N", "an unprintable declaration (print target with no axiom row) is FAIL",
          rec_ub["verdict"] == "FAIL"
          and any("no axiom row" in r for r in fail_reasons(rec_ub)),
          rec_ub["verdict"])
    rec_z = new_record("x.lean", archive)
    rec_z.update({"md5_stable": True, "exit": 0, "log_bytes": 0})
    rec_z["verdict"] = verdict(rec_z)
    c.chk("N", "a 0-byte log with EXIT=0 is UNVERIFIED, never PASS",
          rec_z["verdict"] == "UNVERIFIED", rec_z["verdict"])
    c.chk("N", "the CRLF control is not vacuous: raw bytes really differ",
          open(crlf, "rb").read() != open(p_ok, "rb").read()
          and b"\r" in open(crlf, "rb").read()
          and "\r" not in code2)

    c.chk("N", "a private theorem module is REJECTED_PRIVATE_DECL, never PASS",
          rec_priv["verdict"] == "REJECTED_PRIVATE_DECL"
          and any("PRIVATE_DECLS=2" in r for r in fail_reasons(rec_priv)),
          rec_priv["verdict"])

    p_defonly = _mk(tmpdir, "defonly.lean", SRC_DEFONLY)
    code_d, _, _ = load_source(p_defonly)
    d_def = parse_decls(code_d)
    thm_def = [d for d in d_def if d["kind"] in ("theorem", "lemma")]
    defprop_def = [d for d in d_def if d["kind"] == "def" and d["prop"]]
    rec_def = new_record("x.lean", archive)
    rec_def.update({"md5_stable": True, "exit": 0, "log_bytes": 100,
                    "theorems": 0, "defs_prop": 1, "printed_defs_prop": 0,
                    "unprinted_defs_prop": 1})
    rec_def["verdict"] = verdict(rec_def)
    c.chk("N", "a `def : Prop` is not counted as a theorem and cannot buy PASS",
          thm_def == [] and len(defprop_def) == 1
          and rec_def["verdict"] == "PASS_PARTIAL", rec_def["verdict"])

    p_native = _mk(tmpdir, "native.lean", SRC_NATIVE)
    code_n, _, _ = load_source(p_native)
    rec_n = new_record("x.lean", archive)
    rec_n.update({"md5_stable": True, "exit": 0, "log_bytes": 100,
                  "forbidden_code": code_n.count("native_decide")})
    rec_n["verdict"] = verdict(rec_n)
    c.chk("N", "a source with native_decide is REJECTED_FORBIDDEN_SOURCE",
          code_n.count("native_decide") == 1
          and rec_n["verdict"] == "REJECTED_FORBIDDEN_SOURCE", rec_n["verdict"])

    p_axiom = _mk(tmpdir, "axiom.lean", SRC_AXIOM)
    code_a, _, _ = load_source(p_axiom)
    ax = len(re.findall(r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?axiom\b", code_a))
    rec_a = new_record("x.lean", archive)
    rec_a.update({"md5_stable": True, "exit": 0, "log_bytes": 100,
                  "axiom_source": ax})
    rec_a["verdict"] = verdict(rec_a)
    c.chk("N", "a source with a custom axiom is REJECTED_CUSTOM_AXIOM",
          ax == 1 and rec_a["verdict"] == "REJECTED_CUSTOM_AXIOM", rec_a["verdict"])

    info8 = parse_log(LOG_CLASS8)
    rec_l8 = new_record("x.lean", archive)
    rec_l8.update({"md5_stable": True, "exit": 0, "log_bytes": 100,
                   "sorryax_hits": info8["sorryax_hits"],
                   "sorryax_names": sorted({r["name"] for r in info8["sorryax_rows"]})})
    rec_l8["verdict"] = verdict(rec_l8)
    c.chk("N", "log sorryAx with a clean source is FAIL and names demo_recovers",
          rec_l8["verdict"] == "FAIL"
          and "demo_recovers" in rec_l8["sorryax_names"]
          and any("demo_recovers" in r for r in fail_reasons(rec_l8)),
          repr(fail_reasons(rec_l8)))

    p8 = _mk(tmpdir, "DemoSorryAx.lean", SRC_CLASS8)
    rec8 = gate_one(p8, os.path.join(tmpdir, "archive8"), timeout=120)
    c.chk("N", "class-8 /tmp module (no source sorry) is FAILed by declaration name",
          rec8["sorryax_hits"] >= 1 and rec8["verdict"] == "FAIL"
          and rec8["sorryax_names"] == ["demo_recovers"]
          and any("demo_recovers" in r for r in fail_reasons(rec8)),
          "verdict=%s names=%r exit=%s" % (rec8["verdict"],
                                           rec8["sorryax_names"], rec8["exit"]))

    sum_md5_n = os.path.join(tmpdir, "BadMd5N.lean.summary")
    _write_text(sum_md5_n, "GATE_TOOL=gate_round29.py\nfile=StaleSrc.lean\n"
                           "md5_after=%s\nEXIT=0\nlines=%d\nGATE_VERDICT=PASS\n"
                           % ("f" * 32, real_lines))
    _, st_md5_n, state_md5 = classify_summary(sum_md5_n)
    c.chk("N", "a summary with a wrong md5 is STALE_SUMMARY, not a gate record",
          st_md5_n["state"] == "STALE_SUMMARY" and state_md5 == "STALE_SUMMARY",
          state_md5)
    sum_lines_n = os.path.join(tmpdir, "BadLinesN.lean.summary")
    _write_text(sum_lines_n, "GATE_TOOL=gate_round29.py\nfile=StaleSrc.lean\n"
                             "md5_after=%s\nEXIT=0\nlines=%d\nGATE_VERDICT=PASS\n"
                             % (real_md5, real_lines + 7))
    _, st_lines_n, state_lines = classify_summary(sum_lines_n)
    c.chk("N", "a summary with a wrong line count is STALE_SUMMARY",
          st_lines_n["state"] == "STALE_SUMMARY" and state_lines == "STALE_SUMMARY",
          state_lines)
    c.chk("N", "a non-stale summary is not moved by --fix-move",
          st_ok["state"] == "OK"
          and not any(n.startswith("StaleSrc.lean.STALE.") for n in os.listdir(tmpdir)))

    refs_n = selftest_artifact_refs(SRC_STALE_SELFTEST)
    c.chk("N", "a stale self-test is reported as SELFTEST_ENCODES_ARTIFACT, not run forever",
          len(refs_n) >= 3, repr(refs_n))

    sum_noexit = os.path.join(tmpdir, "NoExit.lean.summary")
    _write_text(sum_noexit, "\n".join(ln for ln in text.splitlines()
                                      if not ln.startswith("EXIT=")) + "\n")
    _, _, state_noexit = classify_summary(sum_noexit)
    c.chk("N", "a summary without EXIT= is REJECTED_NO_EXIT",
          state_noexit == "REJECTED_NO_EXIT", state_noexit)

    sum_foreign = os.path.join(tmpdir, "Foreign.lean.summary")
    _write_text(sum_foreign, "FILE=StaleSrc.lean\nMD5_AFTER=%s\nEXIT=0\n"
                             "LINES=%d\nGATE_VERDICT=PASS\n" % (real_md5, real_lines))
    _, _, state_foreign = classify_summary(sum_foreign)
    c.chk("N", "a foreign-format summary is FOREIGN_FORMAT, never converted into a verdict",
          state_foreign == "FOREIGN_FORMAT", state_foreign)

    return c

# --------------------------------------------------------------------------- #
# re-audit / stale scan modes
# --------------------------------------------------------------------------- #

def reaudit(directory, fix_move=False):
    """Read every `.summary` and refuse to trust a stale one.

    A summary that carries `EXIT=` and whose recorded md5/lines still match the
    source is re-auditable; a stale one is class S and is counted as an error.
    """
    if not os.path.isdir(directory):
        print("REAUDIT: %s is not a directory" % directory)
        return 1
    rows = []
    rejected = stale = drift = no_verdict = not_pass = foreign = 0
    names = sorted(f for f in os.listdir(directory) if f.endswith(".summary"))
    for name in names:
        path = os.path.join(directory, name)
        s, st, state = classify_summary(path)
        if state == "REJECTED_NO_EXIT":
            rejected += 1
        elif state == "STALE_SUMMARY":
            stale += 1
            if st.get("drift", "-") != "-":
                drift += 1
        elif state == "FOREIGN_FORMAT":
            foreign += 1
        elif state == "NO_VERDICT":
            no_verdict += 1
        elif state != "PASS":
            not_pass += 1
        rows.append((name[:-len(".summary")],
                     s["fields"].get("EXIT", "-"),
                     s["fields"].get("errors", "-"),
                     s["fields"].get("printed", "-"),
                     s["fields"].get("theorems_declared", "-"),
                     s["fields"].get("sorryax_in_log", "-"),
                     st.get("drift", "-"),
                     state))
        if fix_move and state == "STALE_SUMMARY":
            move_stale_summary(path)
    print("%-46s %4s %3s %7s %6s %5s %-22s %s"
          % ("summary", "EXIT", "err", "printed", "total", "sAx", "md5", "state"))
    for r in rows:
        print("%-46s %4s %3s %7s %6s %5s %-22s %s" % r)
    print("REAUDIT: %d summary file(s): rejected_no_exit=%d stale_summary=%d "
          "drift=%d no_verdict=%d not_pass=%d foreign_format=%d"
          % (len(rows), rejected, stale, drift, no_verdict, not_pass, foreign))
    return rejected + stale + not_pass


def stale_scan(directory, fix_move=False):
    """Report every .summary whose recorded md5/lines no longer match its source."""
    if not os.path.isdir(directory):
        print("STALE_SCAN: %s is not a directory" % directory)
        return 1
    rows = []
    stale = moved = 0
    names = sorted(f for f in os.listdir(directory) if f.endswith(".summary"))
    for name in names:
        path = os.path.join(directory, name)
        st = stale_status(path)
        if st["state"] == "STALE_SUMMARY":
            stale += 1
        rows.append((name, str(st["recorded_md5"]), str(st["actual_md5"]),
                     str(st["recorded_lines"]), str(st["actual_lines"]),
                     st["state"], "; ".join(st["reasons"]) or "-"))
    print("%-46s %-34s %-34s %7s %7s %-14s %s"
          % ("summary", "recorded md5", "actual md5", "r-lines", "a-lines",
             "state", "why"))
    for r in rows:
        print("%-46s %-34s %-34s %7s %7s %-14s %s" % r)
    if fix_move:
        for name in names:
            path = os.path.join(directory, name)
            if stale_status(path)["state"] == "STALE_SUMMARY" and os.path.exists(path):
                move_stale_summary(path)
                moved += 1
    print("STALE_SCAN: %d summary file(s): stale_summary=%d moved=%d"
          % (len(rows), stale, moved))
    return 0 if stale == 0 or (fix_move and moved == stale) else 1


# --------------------------------------------------------------------------- #
# main
# --------------------------------------------------------------------------- #

def main(argv=None):
    ap = argparse.ArgumentParser(description="round-29 hard gate for Lean modules")
    ap.add_argument("modules", nargs="*",
                    help=".lean paths (default: the seven round-29 artifacts)")
    ap.add_argument("--module", action="append", default=[],
                    help="one .lean path (repeatable)")
    ap.add_argument("--modules", dest="modules_opt", nargs="+", default=[],
                    help="several .lean paths")
    ap.add_argument("--archive", default=ARCHIVE_DEFAULT)
    ap.add_argument("--timeout", type=float, default=900.0,
                    help="per-module compile timeout (s)")
    ap.add_argument("--selftest", action="store_true",
                    help="run the controls and stop")
    ap.add_argument("--reaudit", metavar="DIR", nargs="?", const=ARCHIVE_DEFAULT,
                    help="re-read existing .summary files (class S/4 check)")
    ap.add_argument("--stale", metavar="DIR", nargs="?", const=ARCHIVE_DEFAULT,
                    help="report STALE_SUMMARY files in DIR")
    ap.add_argument("--fix-move", action="store_true",
                    help="rename stale summaries to <base>.STALE.<UTC>.summary")
    ap.add_argument("--selftest-audit", metavar="PATH",
                    help="report md5/byte assertions in another tool's selftest")
    args = ap.parse_args(argv)

    archive = os.path.abspath(args.archive)

    # ---- the tool's own structural audit -------------------------------- #
    audit = ast_call_audit(os.path.abspath(__file__))
    print("AST_AUDIT: tokens=%r sanctioned=%d outside=%d detail=%r"
          % (AUDIT_TOKENS, audit["sanctioned"], audit["outside"],
             {k: [(c["line"], c["func"], c["enclosing"]) for c in v]
              for k, v in audit["calls"].items() if v}))
    print("AST_AUDIT_OK=%s" % ("yes" if audit["ok"] else "no"))
    own_refs = audit_own_selftest(os.path.abspath(__file__))
    print("SELFTEST_ENCODES_ARTIFACT=%d" % len(own_refs))
    for ref in own_refs:
        print("  artifact_ref line=%s kind=%s %s"
              % (ref.get("line"), ref.get("kind"), ref.get("text", "")))
    self_ok = audit["ok"] and not own_refs

    if args.selftest_audit:
        with open(args.selftest_audit, encoding="utf-8", errors="replace") as fh:
            src = fh.read()
        refs = selftest_artifact_refs(src, filename=args.selftest_audit)
        print("SELFTEST_AUDIT: %s refs=%d" % (args.selftest_audit, len(refs)))
        for ref in refs:
            print("  line=%s kind=%s %s"
                  % (ref.get("line"), ref.get("kind"), ref.get("text", "")))
        return 0 if not refs else 1

    with tempfile.TemporaryDirectory(prefix="gate29-selftest-") as tmpdir:
        checker = selftest(tmpdir)
    st_ok = not checker.fails
    print("SELFTEST_PASS=%d/%d  (positive=%d negative=%d)"
          % (checker.n - len(checker.fails), checker.n, checker.pos, checker.neg))
    for f in checker.fails:
        print("SELFTEST_FAIL %s" % f)
    print("LEAN_PATH=%s" % LEAN_PATH)
    print("ARCHIVE=%s" % archive)
    if args.selftest:
        return 0 if (st_ok and self_ok) else 1

    if args.fix_move and args.stale is None and args.reaudit is None:
        args.stale = archive

    if args.stale is not None:
        sd = os.path.abspath(args.stale)
        bad = stale_scan(sd, fix_move=args.fix_move)
        return 0 if (st_ok and self_ok and bad == 0) else 1
    if args.reaudit is not None:
        rd = os.path.abspath(args.reaudit)
        bad = reaudit(rd, fix_move=args.fix_move)
        return 0 if (st_ok and self_ok and bad == 0) else 1

    modules = list(args.modules) + list(args.module) + list(args.modules_opt)
    if not modules:
        modules = list(DEFAULT_MODULES)
    recs = []
    for mod in modules:
        print("\n--- gate %s" % mod)
        sys.stdout.flush()
        rec = gate_one(mod, archive, timeout=args.timeout)
        write_summary(rec, archive)
        recs.append(rec)
        print("    EXIT=%d errors=%d warnings=%d memcap=%d SORRYAX_IN_LOG=%d "
              "printed=%d/%d defs_prop=%d/%d PRIVATE_DECLS=%d UNPRINTED=%d verdict=%s"
              % (rec["exit"], rec["errors"], rec["warnings"], rec["memcap"],
                 rec["sorryax_hits"], rec["printed_theorems"], rec["theorems"],
                 rec["printed_defs_prop"], rec["defs_prop"],
                 rec["private_decls"], rec["unprinted_total"], rec["verdict"]))
        for why in fail_reasons(rec):
            print("    reason: %s" % why)
        sys.stdout.flush()

    lines = [INDEX_HEADER] + [index_row(r) for r in recs]
    payload = "\n".join(lines) + "\n"
    for name in ("INDEX.tsv", "INDEX.LANE-F8.tsv"):
        with open(os.path.join(archive, name), "w", encoding="utf-8") as fh:
            fh.write(payload)
    print("\n%s" % payload.rstrip())

    all_pass = all(r["verdict"] == "PASS" for r in recs)
    ok = all_pass and st_ok and self_ok
    print("GATE_VERDICT=%s  (modules=%d, all_PASS=%s, selftest_pass=%s, ast_audit=%s)"
          % ("PASS" if ok else "FAIL", len(recs), all_pass, st_ok, self_ok))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
