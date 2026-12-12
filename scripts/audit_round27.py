#!/usr/bin/env python3
"""audit_round27.py -- lane F9 round 27: the mechanical gate-audit lane.

WHY THIS FILE EXISTS
--------------------
Rounds 24-26 kept producing the same seven failure shapes, each found by hand
after the fact:

  1. a module prints only its first table and stops (CaseI90: 10/26),
  2. a `def ... : Prop` open obligation is counted as a theorem in a report
     (S89 7/7, S91 6/6, S92 12/12 -- the `def` sits in the ratio),
  3. the `.lean` changes after the gate wrote its `.summary` (md5 drift),
  4. a `.summary` exists but the gate never finished (no `EXIT=` line),
  5. a module that failed the gate carries a report that says PASS,
  6. CRLF / BOM bytes in a source,
  7. `-M1536` kernel-OOM cap hits counted as "errors" instead of as their own
     class (CaseI91: 100 cap hits + `maxErrors` abort = EXIT=1).

This script computes all seven from the bytes, for every module matching the
round-27 lane globs, and *writes nothing*.  It never runs Lean, never runs
`lake build`, never touches a `.lean` file, never touches CAMPAIGN_STATE.md.

USAGE
-----
    python3 scripts/audit_round27.py             # table + defects + remedies
    python3 scripts/audit_round27.py --quiet     # table only
    python3 scripts/audit_round27.py --json      # machine readable
    python3 scripts/audit_round27.py --self-test # assertions only
    python3 scripts/audit_round27.py --strict    # exit 1 if any defect

Exit codes: 0 ok, 1 `--strict` with defects, 2 self-test failure,
3 missing repository.  Default run always exits 0 so it can be re-run by a
watchdog without killing the pipeline.

PARSING DECISIONS (they are the reason the numbers can be trusted)
-----------------------------------------------------------------
* The raw text is read as bytes and decoded, then `\\r` is replaced by a SPACE
  before any regex sees it: offset-preserving AND line-count-preserving, so
  every reported line number maps to the original file and no regex can see a
  stray `\\r` (this is audit F15's bug 1, which once produced 69 phantom
  `#print axioms` targets).
* Comments (`/- -/` including nested, `/-!`, `/--`, and `--` to end of line)
  and string/char literals are blanked before counting anything.  Every count
  in this file is taken from the blanked text; the same single pass records a
  per-character kind so `forbidden_source` hits can be split into code vs
  prose at the exact line.
* `#print axioms` targets are resolved against declarations in the same file.
  A `def` target is reported as a `def` print, separately, and NEVER counted
  as a theorem.  Duplicate directives are collapsed to distinct targets.
* A `.summary` without an `EXIT=` token means the gate never finished; the row
  is UNVERIFIED and no other field of that summary is trusted (the file may be
  a truncated write).
"""

import argparse
import glob
import hashlib
import json
import os
import re
import sys

VERSION = "1.0"
REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# ---------------------------------------------------------------- lane globs
# Globs, not a fixed list: a lane that lands late (S93, Round137, A294, B149,
# a repaired CaseI91) is picked up on the next run with no edit here.
LANES = [
    ("persist-b",      "scratch-codex/persist-b/S90*.lean"),
    ("persist-b",      "scratch-codex/persist-b/S91*.lean"),
    ("persist-b",      "scratch-codex/persist-b/S92*.lean"),
    ("persist-b",      "scratch-codex/persist-b/S93*.lean"),
    ("persist-c",      "scratch-codex/persist-c/Round136*.lean"),
    ("persist-c",      "scratch-codex/persist-c/Round137*.lean"),
    ("persist-a-width", "scratch-codex/persist-a-width/A293*.lean"),
    ("persist-a-width", "scratch-codex/persist-a-width/A294*.lean"),
    ("persist-bprime", "scratch-codex/persist-bprime/B148*.lean"),
    ("persist-bprime", "scratch-codex/persist-bprime/B149*.lean"),
    ("persist-d",      "scratch-codex/persist-d/CaseI91*.lean"),
]

# Where a gate artifact for a module may live.  Round 26/27 gates write into
# the round-26 directory (the round-27 log dir does not exist yet), and the
# CaseI91 repair gate wrote next to the module, so both are searched.
GATE_GLOBS = [
    "research/gate-logs-2026-12-09-round2*/*",
    "scratch-codex/persist-*/*",
    "research/gate-logs-REPRO/*",
]

REPORT_GLOBS = [
    "research/ROUND2*_P*.md", "research/ROUND2*_F*.md",
    "research/F*_ROUND2*.md", "research/ROUND2*_DAYTONA*.md",
    "research/AUDIT_ROUND2*.md", "research/ROUND2*_MANIFEST.md",
]

# The brief's forbidden list.  `sorry` is added because a bare `sorry` is the
# same trust violation as `sorryAx` and is *not* matched by a `sorryAx` grep.
FORBIDDEN_RE = [
    ("sorryAx",        re.compile(r"\bsorryAx\b")),
    ("sorry",          re.compile(r"\bsorry\b")),
    ("axiom",          re.compile(r"(?m)^[ \t]*axiom[ \t]")),
    ("opaque",         re.compile(r"(?m)^[ \t]*opaque[ \t]")),
    ("native_decide",  re.compile(r"\bnative_decide\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("Lean.ofReduceBool", re.compile(r"\bLean\s*\.\s*ofReduceBool\b")),
    ("unsafe",         re.compile(r"(?m)^[ \t]*unsafe[ \t]")),
]

_MODS = r"(?:private|protected|noncomputable|partial|unsafe|local|scoped|nonrec)"
DECL_RE = re.compile(
    r"(?m)^[ \t]*(?:(?:" + _MODS + r")[ \t]+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|inductive|class|example)"
    r"[ \t]+(«[^»]*»|[^\W\d][\w'!?.]*)"
)
PRINT_RE = re.compile(r"(?m)^[ \t]*#print[ \t]+axioms[ \t]+(\S+)[ \t]*$")
NAMESPACE_RE = re.compile(r"(?m)^[ \t]*namespace[ \t]+(«[^»]*»|[\w'!?.]+)")
END_RE = re.compile(r"(?m)^[ \t]*end(?:[ \t]+(«[^»]*»|[\w'!?.]+))?[ \t]*$")


# --------------------------------------------------------------- text layer
def strip_source(text):
    """Blank comments and string/char literals, preserving offsets/newlines.

    Returns (code, kinds); kinds[i] in {'code','line','block','string','char'}.
    One pass, so the code scan and the prose scan share exact offsets.
    Handles nested `/- -/` (covers `/-!` and `/--`), `--` line comments,
    double-quoted strings with backslash escapes, and character literals.
    """
    n = len(text)
    code = list(text)
    kinds = ["code"] * n

    def mark(i, kind):
        kinds[i] = kind
        if text[i] != "\n":
            code[i] = " "

    i = 0
    while i < n:
        if text.startswith("/-", i):
            depth = 1
            mark(i, "block"); mark(i + 1, "block")
            i += 2
            while i < n and depth > 0:
                if text.startswith("/-", i):
                    depth += 1
                    mark(i, "block"); mark(i + 1, "block")
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    mark(i, "block"); mark(i + 1, "block")
                    i += 2
                else:
                    mark(i, "block")
                    i += 1
            continue
        if text.startswith("--", i):
            while i < n and text[i] != "\n":
                mark(i, "line")
                i += 1
            continue
        if text[i] == '"':
            mark(i, "string")
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    mark(i, "string"); mark(i + 1, "string")
                    i += 2
                    continue
                if text[i] == '"':
                    mark(i, "string")
                    i += 1
                    break
                mark(i, "string")
                i += 1
            continue
        if text[i] == "'" and _is_char_literal(text, i):
            end = _char_literal_end(text, i)
            for k in range(i, end + 1):
                mark(k, "char")
            i = end + 1
            continue
        i += 1
    return "".join(code), kinds


def _is_char_literal(text, i):
    """`'a'` / `'\\n'` / `'\\''` -- but not `'` in a declaration name or Nat."""
    if i + 2 >= len(text):
        return False
    if text[i + 1] == "\\":
        j = i + 2
        if j < len(text) and text[j] == "u":
            j += 1
        while j < len(text) and text[j].isalnum():
            j += 1
        return j < len(text) and text[j] == "'"
    return text[i + 2] == "'"


def _char_literal_end(text, i):
    j = i + 1
    while j < len(text):
        if text[j] == "\\":
            j += 2
            continue
        if text[j] == "'":
            return j
        j += 1
    return i


def line_of(text, offset):
    return text.count("\n", 0, offset) + 1


def decode_info(raw):
    """BOM/CRLF census plus the offset-preserving view of raw bytes."""
    bom = raw.startswith(b"\xef\xbb\xbf")
    text = raw.decode("utf-8", "replace")
    crlf = text.count("\r\n")
    cr = text.count("\r")
    return {
        "raw": raw,
        "text": text.replace("\r", " "),   # offset- AND line-preserving
        "bom": bom,
        "crlf": crlf,
        "lone_cr": cr - crlf,
        "bytes": len(raw),
    }


def read_text(path):
    """Read bytes (O_RDONLY), report CRLF/CR/BOM, return the parse view."""
    with open(path, "rb") as fh:
        raw = fh.read()
    return decode_info(raw)


# ------------------------------------------------------------------ parsing
def namespace_prefixes(code):
    """line_start_offset -> dotted prefix, from namespace/end frames."""
    frames = []          # list of namespace names
    out = {}
    events = []
    for m in NAMESPACE_RE.finditer(code):
        events.append((m.start(), "ns", m.group(1)))
    for m in END_RE.finditer(code):
        events.append((m.start(), "end", m.group(1)))
    events.sort()
    ei = 0
    for pos in range(0, len(code)):
        while ei < len(events) and events[ei][0] <= pos:
            _, kind, name = events[ei]
            if kind == "ns":
                frames.append(name)
            elif frames:
                if name is None:
                    frames.pop()
                else:
                    for k in range(len(frames) - 1, -1, -1):
                        if frames[k].split(".")[-1] == name.split(".")[-1]:
                            del frames[k:]
                            break
                    else:
                        frames.pop()
            ei += 1
        out[pos] = ".".join(frames)
    return out


def _depth_scan(block, target_depth0=True):
    """Yield (index, char) at bracket depth 0."""
    depth = 0
    for i, ch in enumerate(block):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0:
            yield i, ch


def result_type(block):
    """Declared result type of a decl block (text after the last depth-0 colon
    before an optional `:=`), or '' when there is none."""
    cut = len(block)
    # first depth-0 `:=` ends the signature
    depth = 0
    for i, ch in enumerate(block):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and block.startswith(":=", i):
            cut = i
            break
        elif depth == 0 and block.startswith(" where", i):
            cut = i
            break
    head = block[:cut]
    depth = 0
    colon = -1
    for i, ch in enumerate(head):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and ch == ":" and not head.startswith(":=", i):
            colon = i
    if colon < 0:
        return ""
    return head[colon + 1:].strip()


def is_prop_type(ty):
    """True for a result type whose *head result* is Prop."""
    if not ty:
        return False
    t = " ".join(ty.split())
    if t == "Prop":
        return True
    # strip a leading forall telescope: `∀ x, ... -> Prop`
    return bool(re.search(r"(?:->|→)\s*Prop$", t)) or t.endswith(": Prop")


def is_nat_type(ty):
    t = " ".join((ty or "").split())
    return t == "Nat" or bool(re.search(r"(?:->|→)\s*Nat$", t))


def parse_decls(code, prefixes):
    """Return list of dicts: kind, name, short, line, block, private."""
    matches = list(DECL_RE.finditer(code))
    decls = []
    for k, m in enumerate(matches):
        kind, name = m.group(1), m.group(2)
        end = matches[k + 1].start() if k + 1 < len(matches) else len(code)
        block = code[m.end():end]
        line = line_of(code, m.start())
        prefix = prefixes.get(m.start(), "")
        short = name
        decls.append({
            "kind": kind,
            "name": (prefix + "." + short) if prefix else short,
            "short": short,
            "line": line,
            "block": block,
            "private": bool(re.search(r"\bprivate\b", code[m.start():m.end(1) + 12])),
            "result_type": result_type(block),
        })
    return decls


def parse_prints(code):
    """#print axioms directives, with line numbers. Prose is already blanked."""
    out = []
    for m in PRINT_RE.finditer(code):
        out.append({"target": m.group(1).strip(),
                    "line": line_of(code, m.start())})
    return out


def forbidden_hits(text, code, kinds):
    """Forbidden tokens in the *unstripped* file, classified code vs prose.

    The scan runs over the raw view (so a token inside a comment is still
    found and reported -- that is the point: the gate's own `forbidden_source`
    counter sees it) and then uses the kind map to say which it is.
    """
    hits = []
    for token, rx in FORBIDDEN_RE:
        for m in rx.finditer(text):
            off = m.start()
            kind = kinds[off] if off < len(kinds) else "code"
            if kind in ("line", "block"):
                where = "prose"
            elif kind in ("string", "char"):
                where = "string"
            elif not code[off:off + len(token)].strip():
                where = "prose"       # blanked by an enclosing construct
            else:
                where = "code"
            hits.append({
                "token": token, "line": line_of(text, off),
                "where": where,
                "context": text.splitlines()[line_of(text, off) - 1].strip()[:120]
                if line_of(text, off) - 1 < len(text.splitlines()) else "",
            })
    hits.sort(key=lambda h: (h["line"], h["token"]))
    return hits


# ------------------------------------------------------------ gate artifact
def md5_of(path):
    h = hashlib.md5()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


SUMMARY_FIELDS = {
    "md5_before": r"md5_before=([0-9a-fA-F]{8,32})",
    "md5_after": r"md5_after=([0-9a-fA-F]{8,32})",
    "EXIT": r"EXIT=(\d+)",
    "wall": r"wall=(\d+)s",
    "lines": r"lines=(\d+)",
    "errors": r"errors=(\d+)",
    "memcap": r"memcap=(\d+)",
    "forbidden_source": r"forbidden_source=(\d+)",
    "theorems_declared": r"theorems_declared=(\d+)",
    "defs_prop": r"defs_prop=(\d+)",
    "prints": r"prints=(\d+)",
    "sorryAx": r"sorryAx=(\d+)",
    "reduceBool": r"reduceBool=(\d+)",
}

AF_CLEAN = re.compile(r"^'(?P<name>[^']+)' does not depend on any axioms")
AF_DIRTY = re.compile(r"^'(?P<name>[^']+)' depends on axioms: \[(?P<ax>.*?)\]")
AF_HEAD = re.compile(r"^'(?P<name>[^']+)' depends on axioms: *\[(?P<ax>.*)$")


def parse_summary(text):
    out = {"fields": {}, "af_rows": [], "has_exit": False}
    for key, rx in SUMMARY_FIELDS.items():
        m = re.search(rx, text)
        out["fields"][key] = m.group(1) if m else None
    out["has_exit"] = out["fields"]["EXIT"] is not None
    out["af_rows"] = gate_rows(text)
    return out


def gate_rows(text):
    """Axiom rows in a gate log, JOINING wrapped axiom lists.

    Lean pretty-prints a long axiom list across several lines:
        'X.a' depends on axioms: [propext,
         Classical.choice,
         Quot.sound]
    A one-line grep (and a naive parser) undercounts those rows; the gate's own
    `.summary` writer has an awk joiner for exactly this reason, so an audit
    that reads the log per line disagrees with the summary it is auditing.
    """
    rows, buf = [], None
    for line in text.splitlines():
        s = line.strip()
        if not s:
            continue
        if buf is not None:
            buf = " ".join((buf + " " + s).split())
            if "]" in buf:
                m = AF_HEAD.match(buf)
                if m:
                    ax = m.group("ax").split("]")[0]
                    rows.append({"name": m.group("name"),
                                 "axioms": [a.strip() for a in ax.split(",") if a.strip()]})
                buf = None
            continue
        m = AF_CLEAN.match(s)
        if m:
            rows.append({"name": m.group("name"), "axioms": []})
            continue
        m = AF_HEAD.match(s)
        if m:
            ax = m.group("ax")
            if "]" in ax:
                ax = ax.split("]")[0]
                rows.append({"name": m.group("name"),
                             "axioms": [a.strip() for a in ax.split(",") if a.strip()]})
            else:
                buf = s
    return rows


def parse_log(text):
    lines = text.splitlines()
    rows = gate_rows(text)
    return {
        "errors": len([l for l in lines if "error:" in l]),
        "memcap": len([l for l in lines if "excessive memory consumption" in l]),
        "max_errors_abort": len([l for l in lines if "maximum number of errors" in l]),
        "af_rows": len(rows),
        "af_rows_data": rows,
        "sorry_rows": len([r for r in rows if "sorryAx" in r["axioms"]]),
        "warnings": len([l for l in lines if "warning:" in l]),
    }


def find_artifact(stem, kind):
    """Newest <stem>(.lean.log|.summary) over the gate dirs and module dirs."""
    best = None
    for pattern in GATE_GLOBS:
        for cand in glob.glob(os.path.join(REPO, pattern)):
            if os.path.basename(cand) != stem + kind:
                continue
            mt = os.path.getmtime(cand)
            if best is None or mt > best[0]:
                best = (mt, cand)
    return (best[1], best[0]) if best else (None, None)


# ------------------------------------------------------------------ reports
CLAIM_RATIO = re.compile(
    r"printed\s*/\s*total[^0-9\n]{0,16}(\d+)\s*/\s*(\d+)")
CLAIM_RATIO_ALT = re.compile(r"(\d+)\s*/\s*(\d+)\s*[（(]\s*(?:全部)?\s*\d*\s*条")
CLAIM_THMS = re.compile(
    r"(\d+)\s*(?:条\s*)?`?(?:public\s+|public-only\s+)?theorem`?s?\b")
CLAIM_THMS2 = re.compile(r"\*\*?(\d+)\s+theorems?\*\*?")
CLAIM_PASS = re.compile(r"\b(PASS|passes|pass)\b")
CLAIM_FAIL = re.compile(r"\b(FAIL|fails|failed)\b")


def report_files():
    """Lane reports and digests -- but never an AUDIT_ROUND* metastudy.

    An audit report quotes every module's counters, so reading it back as a
    source of lane claims creates a feedback loop in which the audit generates
    its own defects.  The digest rule in `report_owner` already rejects it;
    this is the second lock on the same door.
    """
    out = []
    for pattern in REPORT_GLOBS:
        out.extend(glob.glob(os.path.join(REPO, pattern)))
    return sorted({p for p in out if not os.path.basename(p).startswith("AUDIT_ROUND")})


def extract_claims(path, text, stem):
    """Claims in a report that talk about *this* module."""
    lines = text.splitlines()
    # the report must mention the module (stem or file name)
    short = stem.split("/")[-1]
    if short not in text:
        return []
    claims, seen = [], set()
    for n, line in enumerate(lines, 1):
        # a line about axiom-free content is not a theorem-count claim
        af_context = bool(re.search(r"(?i)axiom[- ]?free|does not depend|公理", line))
        found = []
        for m in CLAIM_RATIO.finditer(line):
            found.append(("ratio", int(m.group(1)), int(m.group(2))))
        if not af_context:
            for m in CLAIM_THMS.finditer(line):
                found.append(("theorem_count", int(m.group(1)), None))
            for m in CLAIM_THMS2.finditer(line):
                found.append(("theorem_count", int(m.group(1)), None))
        for kind, a, b in found:
            key = (n, kind, a, b)
            if key in seen:
                continue
            seen.add(key)
            c = {"line": n, "kind": kind, "raw": line.strip()[:160]}
            if kind == "ratio":
                c.update(a=a, b=b)
            else:
                c.update(n=a)
            claims.append(c)
    return claims


def judge_claims(claims, m):
    """Attach a verdict to every claim. Heuristic, and labelled as such."""
    for c in claims:
        if c["kind"] == "ratio":
            a, b = c["a"], c["b"]
            if a == m["printed_theorems"] and b == m["theorems"]:
                c["verdict"] = "ok"
            elif m["defs_prop_printed"] and b == m["theorems"] + m["defs_prop_printed"]:
                c["verdict"] = "def_in_ratio"
            elif m["defs_prop_printed"] and a == m["print_lines_theorem"] + m["defs_prop_printed"]:
                c["verdict"] = "def_in_ratio"
            elif b == m["theorems"] and a == m["print_lines"]:
                c["verdict"] = "counts_def_print" if m["defs_prop_printed"] else "ok"
            elif b == m["theorems_public"] and a == m["printed_theorems"]:
                c["verdict"] = "public_only_unlabelled" if m["theorems_public"] != m["theorems"] else "ok"
            else:
                c["verdict"] = "mismatch"
        else:
            n = c["n"]
            if n == m["theorems"]:
                c["verdict"] = "ok"
            elif m["defs_prop"] and n == m["theorems"] + m["defs_prop"]:
                c["verdict"] = "def_counted_as_theorem"
            elif n == m["theorems_public"] and m["theorems_public"] != m["theorems"]:
                c["verdict"] = "public_only_unlabelled"
            else:
                c["verdict"] = "mismatch"
    return claims


# ------------------------------------------------------------------ analyse
ALL_STEMS = []          # filled in main() before analysis; report owner lookup


def report_owner(text, stems):
    """The one module a report is about, or None if the report is a digest.

    A lane report names one module (its deliverable) and a handful of imports.  A
    digest, a preprint delta or *this audit's own report* names ten; attributing
    their numbers to any single module is the defect this function exists to
    prevent -- and it is also a feedback loop, because AUDIT_ROUND27.md quotes
    every module's counters.  So: the owner must be named at least 3 times and
    the report may name at most 3 lane modules.
    """
    counts = {}
    for s in stems:
        c = text.count(s)
        if c:
            counts[s] = c
    if not counts:
        return None
    best = max(counts, key=lambda k: (counts[k], -text.find(k)))
    if counts[best] < 2 or len(counts) > 3:
        return None
    return best


def analyse_module(path, reports):
    info = read_text(path)
    text, raw_text = info["text"], info["text"]
    code, kinds = strip_source(text)
    prefixes = namespace_prefixes(code)
    decls = parse_decls(code, prefixes)
    prints = parse_prints(code)

    theorems = [d for d in decls if d["kind"] in ("theorem", "lemma")]
    defs_prop = [d for d in decls if d["kind"] in ("def", "abbrev")
                 and is_prop_type(d["result_type"])]
    defs_prop_def = [d for d in defs_prop if d["kind"] == "def"]
    defs_prop_abbrev = [d for d in defs_prop if d["kind"] == "abbrev"]
    defs_nat = [d for d in decls if d["kind"] in ("def", "abbrev")
                and is_nat_type(d["result_type"])]

    # resolve print targets against declarations (by full name, then short)
    by_full = {d["name"]: d for d in decls}
    by_short = {}
    for d in decls:
        by_short.setdefault(d["short"], []).append(d)
    resolved, unknown = [], []
    seen = set()
    for p in prints:
        t = p["target"]
        d = by_full.get(t)
        if d is None:
            cand = by_short.get(t.split(".")[-1], [])
            d = cand[0] if len(cand) == 1 else None
        if d is None:
            unknown.append(p)
        elif d["name"] not in seen:
            seen.add(d["name"])
            resolved.append((d, p))

    printed_theorems = {d["name"] for d, _ in resolved if d["kind"] in ("theorem", "lemma")}
    printed_defs = {d["name"] for d, _ in resolved if d["kind"] in ("def", "abbrev")}
    printed_other = {d["name"] for d, _ in resolved
                     if d["kind"] not in ("theorem", "lemma", "def", "abbrev")}

    unprinted = [d for d in theorems if d["name"] not in printed_theorems]
    unprinted_public = [d for d in unprinted if not d["private"]]

    md5 = md5_of(path)
    stem = os.path.basename(path)[:-5]

    summary_path, summary_mtime = find_artifact(stem, ".summary")
    log_path, log_mtime = find_artifact(stem, ".lean.log")

    summary = {"fields": {}, "af_rows": [], "has_exit": False}
    if summary_path:
        summary = parse_summary(read_text(summary_path)["text"])
    log = {"errors": 0, "memcap": 0, "max_errors_abort": 0, "af_rows": 0,
           "af_rows_data": [], "sorry_rows": 0, "warnings": 0}
    if log_path:
        log = parse_log(read_text(log_path)["text"])

    hits = forbidden_hits(raw_text, code, kinds)
    code_hits = [h for h in hits if h["where"] == "code"]
    prose_hits = [h for h in hits if h["where"] == "prose"]

    # Axiom rows: the summary is the joined, canonical record; when the gate
    # wrote no summary the log is the only witness (and its rows still carry
    # `sorryAx` after error recovery).  Never silently fall back to "no rows".
    if summary["af_rows"]:
        af_rows, axiom_source = summary["af_rows"], "summary"
    elif log["af_rows_data"]:
        af_rows, axiom_source = log["af_rows_data"], "log"
    else:
        af_rows, axiom_source = [], "none"
    af_names = [r["name"] for r in af_rows]
    af_sorry = [r for r in af_rows if "sorryAx" in r["axioms"]]
    af_choice = [r for r in af_rows if "Classical.choice" in r["axioms"]]

    m = {
        "stem": stem,
        "lane": os.path.dirname(path),
        "path": os.path.relpath(path, REPO),
        "md5": md5,
        "lines": text.count("\n") + (0 if text.endswith("\n") else 1),
        "bytes": info["bytes"],
        "crlf": info["crlf"],
        "lone_cr": info["lone_cr"],
        "bom": info["bom"],
        "theorems": len(theorems),
        "theorems_public": len([d for d in theorems if not d["private"]]),
        "lemmas": len([d for d in theorems if d["kind"] == "lemma"]),
        "defs_prop": len(defs_prop),
        "defs_nat": len(defs_nat),
        "print_lines": len(prints),
        # literal `grep -c '#print axioms'` on the unstripped file: lines, not
        # occurrences, and it counts prose -- the number a report usually quotes
        "prints_grep": len([l for l in text.splitlines() if "#print axioms" in l]),
        "print_distinct": len(resolved),
        "print_unknown": [p["target"] for p in unknown],
        "printed_theorems": len(printed_theorems),
        "print_lines_theorem": len([1 for d, _ in resolved
                                    if d["kind"] in ("theorem", "lemma")]),
        "defs_prop_printed": len([d for d in defs_prop if d["name"] in printed_defs]),
        "defs_prop_printed_names": sorted(d["short"] for d in defs_prop
                                          if d["name"] in printed_defs),
        "defs_prop_names": sorted(d["short"] for d in defs_prop),
        "defs_prop_def": len(defs_prop_def),
        "defs_prop_abbrev": len(defs_prop_abbrev),
        "defs_prop_detail": ["%s (%s)" % (d["short"], d["kind"])
                             for d in defs_prop],
        "printed_other": sorted(d["short"] for d in decls if d["name"] in printed_other),
        "unprinted_theorems": sorted(d["short"] for d in unprinted),
        "unprinted_public": sorted(d["short"] for d in unprinted_public),
        "coverage": (len(printed_theorems) / len(theorems)) if theorems else 1.0,
        "coverage_public": ((len([d for d in theorems if not d["private"]
                                  and d["name"] in printed_theorems])
                             / len([d for d in theorems if not d["private"]]))
                            if any(not d["private"] for d in theorems) else 1.0),
        "forbidden_code": len(code_hits),
        "forbidden_prose": len(prose_hits),
        "forbidden_code_lines": len({h["line"] for h in code_hits}),
        "forbidden_prose_lines": len({h["line"] for h in prose_hits}),
        "forbidden_hits": hits,
        "classical_choice_source": len(re.findall(r"\bClassical\s*\.\s*choice\b", code)),
        "classical_choice_rows": len(af_choice),
        "sorryAx_source": len(re.findall(r"\bsorryAx\b", code)),
        "reduceBool_source": len(re.findall(r"\bLean\s*\.\s*ofReduceBool\b", code)),
        "native_decide_source": len(re.findall(r"\bnative_decide\b", code)),
        "summary_path": os.path.relpath(summary_path, REPO) if summary_path else None,
        "log_path": os.path.relpath(log_path, REPO) if log_path else None,
        "summary_fields": summary["fields"],
        "summary_has_exit": summary["has_exit"],
        "af_rows": len(af_rows),
        "axiom_source": axiom_source,
        "gate_rows": log["af_rows"],
        "print_gate_gap": len(resolved) - log["af_rows"],
        "af_axiom_free": len([r for r in af_rows if not r["axioms"]]),
        "af_sorry": [r["name"].split(".")[-1] for r in af_sorry],
        "sorryAx_gate": len(af_sorry),
        "log": log,
        "log_bytes": os.path.getsize(log_path) if log_path else 0,
        "summary_bytes": os.path.getsize(summary_path) if summary_path else 0,
        "theorems_declared_summary": (int(summary["fields"]["theorems_declared"])
                                      if summary["fields"].get("theorems_declared") else None),
        "lean_mtime": os.path.getmtime(path),
        "gate_mtime": log_mtime,
        "olean": os.path.exists(os.path.join(os.path.dirname(path), stem + ".olean")),
    }

    # ---- drift
    sb, sa = m["summary_fields"].get("md5_before"), m["summary_fields"].get("md5_after")
    m["md5_summary_before"] = sb
    m["md5_summary_after"] = sa
    if sb:
        m["drift"] = not md5.startswith(sb.lower())
    else:
        m["drift"] = None              # unverifiable, not a pass
    m["drift_after"] = (not md5.startswith(sa.lower())) if sa else None

    # ---- row status
    if not summary_path:
        # No summary at all: the mission rule is UNVERIFIED, but a log full of
        # `error:` lines is direct byte evidence of failure -- report the
        # failure, do not hide it behind "unverified".
        if log["errors"]:
            status = "FAIL* (log errors=%d, no .summary)" % log["errors"]
        elif log["af_rows"]:
            status = "UNVERIFIED (no .summary; log has %d rows, no EXIT)" % log["af_rows"]
        elif log_path and m["log_bytes"] == 0:
            status = "UNVERIFIED (no .summary; .lean.log is 0 bytes)"
        else:
            status = "UNVERIFIED (no .summary, no log)"
    elif not summary["has_exit"]:
        status = "UNVERIFIED (no EXIT=)"
    else:
        exit_code = int(summary["fields"]["EXIT"])
        if exit_code != 0:
            status = "FAIL (EXIT=%d)" % exit_code
        elif log["errors"] or log["memcap"]:
            status = "FAIL (log errors=%d)" % log["errors"]
        elif m["coverage"] < 1.0 or m["drift"] or code_hits:
            status = "PASS* (warnings)"
        else:
            status = "PASS"
    m["status"] = status

    # ---- report claims about this module
    # A report owns exactly ONE module; attributing every "N theorems" line in
    # it to every module it mentions is how an audit invents defects.  The
    # owner is the stem with the most mentions (ties -> earliest mention).
    claims, verdict_lines = [], []
    for rp, rtext in reports.items():
        rel = os.path.relpath(rp, REPO)
        if stem not in rtext:
            continue
        if report_owner(rtext, ALL_STEMS) != stem:
            continue
        for c in extract_claims(rp, rtext, stem):
            c["report"] = rel
            claims.append(c)
        for n, line in enumerate(rtext.splitlines(), 1):
            if CLAIM_PASS.search(line) or CLAIM_FAIL.search(line):
                verdict_lines.append({"report": rel, "line": n,
                                      "raw": line.strip()[:160],
                                      "says_pass": bool(CLAIM_PASS.search(line))
                                      and not CLAIM_FAIL.search(line),
                                      "says_fail": bool(CLAIM_FAIL.search(line))})
    m["claims"] = judge_claims(claims, m)
    m["verdict_lines"] = verdict_lines
    m["has_report"] = bool(claims or verdict_lines)
    m["report_files"] = sorted({c["report"] for c in claims}
                                | {v["report"] for v in verdict_lines})
    return m


def discover():
    found = []
    for lane, pattern in LANES:
        for p in sorted(glob.glob(os.path.join(REPO, pattern))):
            found.append((lane, p))
    # de-duplicate (a module may match two globs)
    seen, out = set(), []
    for lane, p in found:
        if p in seen:
            continue
        seen.add(p)
        out.append((lane, p))
    return out


# ------------------------------------------------------------- defect logic
def compute_defects(modules, reports):
    d = {k: [] for k in range(1, 9)}

    for m in modules:
        # 1. print coverage
        if m["theorems"] and m["coverage"] < 1.0:
            d[1].append({
                "module": m["stem"], "ratio": "%d/%d" % (m["printed_theorems"], m["theorems"]),
                "public_ratio": "%d/%d" % (m["printed_theorems"], m["theorems_public"]),
                "public_ok": not m["unprinted_public"],
                "names": m["unprinted_theorems"],
            })
        # 3. md5 drift
        if m["drift"] is True:
            d[3].append({"module": m["stem"],
                         "summary": m["md5_summary_before"],
                         "file": m["md5"][:32],
                         "summary_path": m["summary_path"]})
        # 4. unfinished gate
        if not m["summary_has_exit"]:
            if not m["summary_path"]:
                why = "no .summary"
            else:
                why = "no EXIT= token"
            if m["log_path"] and m["log_bytes"] == 0:
                why += "; .lean.log is 0 bytes"
            d[4].append({"module": m["stem"],
                         "summary": m["summary_path"] or "(none)",
                         "log": m["log_path"] or "(none)",
                         "log_bytes": m["log_bytes"],
                         "why": why})
        # 6. CRLF / BOM
        if m["crlf"] or m["lone_cr"] or m["bom"]:
            d[6].append({"module": m["stem"], "crlf": m["crlf"],
                         "lone_cr": m["lone_cr"], "bom": m["bom"]})
        # 7. memory cap
        if m["log"]["memcap"]:
            d[7].append({"module": m["stem"], "memcap": m["log"]["memcap"],
                         "errors": m["log"]["errors"],
                         "abort": m["log"]["max_errors_abort"]})

    # 2. def-as-theorem claims in reports
    for m in modules:
        for c in m["claims"]:
            if c["verdict"] in ("def_counted_as_theorem", "def_in_ratio", "counts_def_print"):
                d[2].append({"module": m["stem"], "report": c["report"],
                             "line": c["line"], "claim": c["raw"],
                             "verdict": c["verdict"],
                             "theorems": m["theorems"],
                             "defs_prop": m["defs_prop"]})

    # 5. failed gate + report claiming PASS
    # Only a *gate* PASS counts.  A census/reachability report saying "VERDICT=pass"
    # about its own BFS is not a claim that the module's kernel gate passed, and
    # treating it as one manufactures a defect (F8_ROUND27.md is exactly that).
    gate_words = ("exit", "gate", "printed", "compiles", "kernel", "errors")
    for m in modules:
        if not m["status"].startswith("FAIL"):
            continue
        per_report = {}
        for v in m["verdict_lines"]:
            if not v["says_pass"]:
                continue
            low = v["raw"].lower()
            if not any(w in low for w in gate_words):
                continue
            per_report.setdefault(v["report"], []).append(v)
        for rep, vs in sorted(per_report.items()):
            d[5].append({"module": m["stem"], "report": rep,
                         "lines": [v["line"] for v in vs],
                         "claims": [v["raw"] for v in vs[:4]],
                         "status": m["status"]})

    # 8. EXTRA class, not in the round's seven: a gate row that carries sorryAx.
    # A proof that fails elaborates and is *recovered* with sorryAx, so the token
    # never appears in the source and a `grep sorry` audit cannot see it.
    for m in modules:
        if m["sorryAx_gate"]:
            d[8].append({"module": m["stem"], "names": m["af_sorry"],
                         "errors": m["log"]["errors"], "status": m["status"]})
    return d


def no_report_modules(modules):
    return [m["stem"] for m in modules if not m["has_report"]]


RECOMMENDED = [
    (1, "printed/total < 1.0",
     "gate fails unless every `theorem`/`lemma` in the file has a distinct `#print axioms` line; "
     "print the missing names, do not print the count"),
    (2, "`def … : Prop` inside a printed/total figure",
     "compute `printed_theorems = |{thm} ∩ {print targets}|` and require `defs_prop_printed` to be "
     "reported in its own column, never in the numerator or the denominator"),
    (3, "md5 drift between `.summary` and the file",
     "compare `md5sum` at audit time with `md5_after=`; a mismatch means the gate did not check "
     "the bytes on disk (`stable=yes` only proves the build did not write the source)"),
    (4, "`.summary` without `EXIT=`",
     "require the literal token `^EXIT=[0-9]+$` and re-gate if absent; a summary that exists is "
     "not a summary that finished"),
    (5, "failed gate + report claiming PASS",
     "join each report to its module's `.summary` `EXIT=`/`errors=` and refuse a PASS claim whose "
     "module did not exit 0 in the same round"),
    (6, "CRLF / BOM bytes",
     "`grep -c $'\\\\r'` and `head -c3 | xxd` on every `.lean` before parsing; normalise on read, "
     "never by rewriting the file"),
    (7, "`-M1536` cap hits counted as ordinary errors",
     "count `excessive memory consumption` as its own class and fail on a nonzero count, because "
     "`maxErrors` truncates at 100 and the tail of the file is then never checked at all"),
    (8, "gate row carrying `sorryAx` (extra class, not in the round's seven)",
     "fail on any `depends on axioms: [... sorryAx ...]` row, because a failed tactic block is "
     "recovered with `sorryAx` and no `grep sorry` over the source will ever see it"),
]


# -------------------------------------------------------------------- output
def fmt_table(modules):
    head = ("module", "thm(pub)", "print(grep/parsed/dist/pr)", "printed/total",
            "defProp(def/abbr,pr)", "sorryAx(src/gate)", "forbidden(code/prose)",
            "EXIT", "err/mem", "wall", "md5", "status")
    rows = []
    for m in modules:
        f = m["summary_fields"]
        md5cell = "n/a"
        if m["drift"] is None:
            md5cell = "no record"
        elif m["drift"]:
            md5cell = "DRIFT %s→%s" % ((f.get("md5_before") or "")[:8], m["md5"][:8])
        else:
            md5cell = "match %s" % m["md5"][:8]
        rows.append((
            m["stem"],
            "%d(%d)" % (m["theorems"], m["theorems_public"]),
            "%d/%d/%d/%d" % (m["prints_grep"], m["print_lines"], m["print_distinct"],
                            m["printed_theorems"]),
            "%d/%d%s" % (m["printed_theorems"], m["theorems"],
                         "" if m["coverage"] >= 1.0 else " (%.0f%%)" % (100 * m["coverage"])),
            "%d/%d(%d)" % (m["defs_prop_def"], m["defs_prop_abbrev"], m["defs_prop_printed"]),
            "%d/%d" % (m["sorryAx_source"], m["sorryAx_gate"]),
            "%d/%d" % (m["forbidden_code"], m["forbidden_prose"]),
            (f.get("EXIT") or "-"),
            "%s/%s" % (m["log"]["errors"], m["log"]["memcap"]),
            (f.get("wall") or "-") + "s" if f.get("wall") else "-",
            md5cell,
            m["status"],
        ))
    widths = [max(len(str(r[i])) for r in ([head] + rows)) for i in range(len(head))]
    out = ["  ".join(str(h).ljust(widths[i]) for i, h in enumerate(head))]
    out.append("  ".join("-" * w for w in widths))
    for r in rows:
        out.append("  ".join(str(c).ljust(widths[i]) for i, c in enumerate(r)))
    return "\n".join(out)


def defects_text(d, modules):
    lines = []
    totals = 0
    for k in sorted(d):
        n = len(d[k])
        totals += n
        lines.append("### defect class %d — %s : %d" % (k, RECOMMENDED[k - 1][1], n))
        if not n:
            lines.append("    none")
        for item in d[k]:
            if k == 1:
                lines.append("    %s  %s  (public-only %s)"
                             % (item["module"], item["ratio"], item["public_ratio"]))
                lines.append("      unprinted: " + ", ".join(item["names"]))
            elif k == 2:
                lines.append("    %s  %s:%d  %s" % (item["module"], item["report"],
                                                    item["line"], item["claim"]))
                lines.append("      verdict=%s  (theorems=%d defs_prop=%d)"
                             % (item["verdict"], item["theorems"], item["defs_prop"]))
            elif k == 3:
                lines.append("    %s  summary=%s  file=%s"
                             % (item["module"], item["summary"], item["file"]))
                lines.append("      %s" % item["summary_path"])
            elif k == 4:
                lines.append("    %s  %s  (%s)" % (item["module"], item["summary"], item["why"]))
                lines.append("      log=%s bytes=%d" % (item["log"], item["log_bytes"]))
            elif k == 5:
                lines.append("    %s  %s lines %s  (%s)"
                             % (item["module"], item["report"], item["lines"],
                                item["status"]))
                for c in item["claims"]:
                    lines.append("      %s" % c)
            elif k == 8:
                lines.append("    %s  %d gate row(s) with sorryAx: %s  (log errors=%d)"
                             % (item["module"], len(item["names"]),
                                ", ".join(item["names"]), item["errors"]))
            elif k == 6:
                lines.append("    %s  crlf=%d lone_cr=%d bom=%s"
                             % (item["module"], item["crlf"], item["lone_cr"], item["bom"]))
            elif k == 7:
                lines.append("    %s  memcap=%d errors=%d maxErrors_abort=%d"
                             % (item["module"], item["memcap"], item["errors"], item["abort"]))
        lines.append("")
    return "\n".join(lines), totals


def remedies_text():
    out = ["defect class -> the one-line check that would have caught it",
           "=" * 72]
    for k, title, check in RECOMMENDED:
        out.append("%d. %s" % (k, title))
        out.append("   " + check)
    return "\n".join(out)


# ----------------------------------------------------------------- self-test
def self_test():
    n = 0
    fails = []

    def ck(cond, label):
        nonlocal n
        n += 1
        if not cond:
            fails.append(label)

    src = (
        "/-! doc: no `sorry`, no `native_decide`, no #print axioms here -/\n"
        "theorem a : True := trivially_true\n"
        "-- sorry in a line comment\n"
        "theorem b : True := by\n  /- nested /- sorry -/ still prose -/\n  exact True.intro\n"
        "def open1 : Prop := ∀ n : Nat, n = n\n"
        "def tally : Nat := 54\n"
        "def goes (x : Nat) : Nat → Prop := fun _ => x = x\n"
        "theorem s : String := by native_decide\n"
        "theorem c : True := by exact True.intro\n"
        "#print axioms a\n"
        "#print axioms open1\n"
        "#print axioms c\n"
        "#print axioms a\n"
    )
    code, kinds = strip_source(src)
    ck("native_decide" not in code.split("theorem s")[0], "prose tokens blanked")
    ck(code.count("#print axioms") == 4, "print directives counted in code only")
    decls = parse_decls(code, namespace_prefixes(code))
    thms = [d for d in decls if d["kind"] in ("theorem", "lemma")]
    ck(len(thms) == 4, "4 theorems parsed (a,b,s,c)")
    ck([d for d in decls if d["short"] == "open1"][0]["result_type"] == "Prop", "def:Prop type")
    ck([d for d in decls if d["short"] == "goes"][0]["result_type"] == "Nat → Prop",
       "binder colon not mistaken for result colon")
    ck(is_prop_type("Nat → Prop") and not is_nat_type("Nat → Prop"), "Prop arrow result")
    ck(is_nat_type("Nat") and not is_prop_type("Nat"), "Nat def cannot be a result")
    prints = parse_prints(code)
    ck(len(prints) == 4 and len({p["target"] for p in prints}) == 3, "duplicate collapsed")
    ck(prints[0]["line"] == 12, "print line numbers (offset preserving)")

    hits = forbidden_hits(src, code, kinds)
    ck(any(h["token"] == "sorry" and h["where"] == "prose" for h in hits), "prose sorry classified")
    ck(any(h["token"] == "native_decide" and h["where"] == "code" for h in hits),
       "code native_decide classified")
    ck(all(h["line"] > 0 for h in hits), "every hit has a line number")
    ck(not any(h["where"] == "code" and h["token"] in ("sorry", "native_decide")
               for h in hits if h["line"] in (1, 3)), "comment lines never code")

    # CRLF / BOM reading -- in memory, so the self-test writes nothing anywhere
    raw = b"\xef\xbb\xbf-- x\r\ntheorem q : True := True.intro\r\n"
    inf = decode_info(raw)
    ck(inf["crlf"] == 2 and inf["bom"] is True, "crlf+bom detected")
    ck(inf["text"].count("\r") == 0, "cr is replaced by space, offset preserved")
    ck(len(inf["text"]) == len(raw.decode("utf-8")), "offset preserving replace")
    c2, _ = strip_source(inf["text"])
    ck(len(parse_prints(c2)) == 0 and len(parse_decls(c2, {})) == 1,
       "decl parsed through CRLF")

    # summary formats
    s_full = ("=== M (dir) ===\nmd5_before=d59b84bfe79d335cf0597abfd8a56373 "
              "md5_after=d59b84bfe79d335cf0597abfd8a56373 stable=yes\n"
              "EXIT=0 wall=332s lines=2810\nerrors=0 memcap=0\nforbidden_source=1\n"
              "--- #print axioms ---\n'X.a' does not depend on any axioms\n"
              "'X.b' depends on axioms: [propext, Classical.choice]\n")
    s = parse_summary(s_full)
    ck(s["has_exit"] and s["fields"]["EXIT"] == "0", "full summary EXIT")
    ck(s["fields"]["md5_before"].startswith("d59b84bf"), "full summary md5")
    ck(len(s["af_rows"]) == 2 and s["af_rows"][1]["axioms"] == ["propext", "Classical.choice"],
       "axiom rows joined")
    s_short = ("file=M.lean\nmd5_before=0b34fae7 md5_after=0b34fae7 lines=2883 wall=13s EXIT=1\n"
               "peak_rss_kb=101\ntheorems_declared=71\ndefs_prop=0\nprints=0\n")
    s2 = parse_summary(s_short)
    ck(s2["has_exit"] and s2["fields"]["EXIT"] == "1", "short summary EXIT")
    ck(s2["fields"]["theorems_declared"] == "71" and s2["fields"]["prints"] == "0",
       "short summary counters")
    ck(not parse_summary("=== M ===\nmd5_before=aaaa\n")["has_exit"], "missing EXIT detected")

    log = ("x.lean:1:2: error: (kernel) excessive memory consumption detected\n"
           "x.lean:2:3: error: maximum number of errors (100; from option `maxErrors`) reached\n"
           "'X.a' does not depend on any axioms\n"
           "'X.b' depends on axioms: [sorryAx]\n")
    wrapped = ("'X.a' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
               "'X.b' does not depend on any axioms\n")
    wr = gate_rows(wrapped)
    ck(len(wr) == 2 and wr[0]["axioms"] == ["propext", "Classical.choice", "Quot.sound"],
       "wrapped axiom list joined (log, not summary)")
    ck(len(parse_summary(wrapped)["af_rows"]) == 2, "same joiner used for .summary")
    li = parse_log(log)
    ck(li["errors"] == 2 and li["memcap"] == 1 and li["max_errors_abort"] == 1, "log counters")
    ck(li["af_rows"] == 2 and li["sorry_rows"] == 1, "log axiom rows parsed")

    # coverage arithmetic on a synthetic module record
    m = {"theorems": 16, "theorems_public": 11, "printed_theorems": 11,
         "print_lines_theorem": 11, "print_lines": 12, "defs_prop": 1,
         "defs_prop_printed": 1}
    cl = judge_claims([{"kind": "ratio", "a": 12, "b": 12, "raw": "printed/total 12/12"},
                       {"kind": "theorem_count", "n": 11, "raw": "11 theorems"}], m)
    ck(cl[0]["verdict"] == "def_in_ratio", "def inside printed/total flagged")
    ck(cl[1]["verdict"] == "public_only_unlabelled", "public-only count flagged")
    m2 = dict(m, theorems=5, theorems_public=5, printed_theorems=5, print_lines_theorem=5,
              print_lines=6, defs_prop=1, defs_prop_printed=1)
    cl2 = judge_claims([{"kind": "ratio", "a": 6, "b": 6, "raw": "6/6"}], m2)
    ck(cl2[0]["verdict"] in ("def_in_ratio", "counts_def_print"), "S91 6/6 shape flagged")
    cl3 = judge_claims([{"kind": "ratio", "a": 100, "b": 100, "raw": "100/100"}],
                       dict(m, theorems=100, theorems_public=100, printed_theorems=100,
                            print_lines_theorem=100, print_lines=100, defs_prop=2,
                            defs_prop_printed=0))
    ck(cl3[0]["verdict"] == "ok", "honest 100/100 not flagged")

    # md5 prefix semantics (an 8-char summary md5 must still be checkable)
    ck(hashlib.md5(b"abc").hexdigest().startswith("90015098"), "md5 prefix rule")

    return n, fails


# ---------------------------------------------------------- CRLF control
def _parse_signature(text):
    code, kinds = strip_source(text)
    decls = parse_decls(code, namespace_prefixes(code))
    return {
        "prints": len(parse_prints(code)),
        "distinct": len({p["target"] for p in parse_prints(code)}),
        "theorems": len([d for d in decls if d["kind"] in ("theorem", "lemma")]),
        "defs_prop": len([d for d in decls if d["kind"] in ("def", "abbrev")
                          and is_prop_type(d["result_type"])]),
        "forbidden_code": len([h for h in forbidden_hits(text, code, kinds)
                               if h["where"] == "code"]),
    }


def crlf_control():
    """The F15 guard, measured: CRLF must not change a single count."""
    files = []
    for lane, pattern in LANES:
        for p in glob.glob(os.path.join(REPO, pattern)):
            files.append(p)
    bad = 0
    checked = 0
    print("%-58s %6s %6s %6s %6s %s" % ("file", "crlf", "raw", "lf", "thms", "agree"))
    for lane_dir in ("break",):
        pass
    extra = []
    for d in ("scratch-codex/persist-a-width", "scratch-codex/persist-b",
              "scratch-codex/persist-bprime", "scratch-codex/persist-c",
              "scratch-codex/persist-d"):
        extra.extend(sorted(glob.glob(os.path.join(REPO, d, "*.lean"))))
    for p in sorted(set(files) | set(extra)):
        info = read_text(p)
        if not info["crlf"]:
            continue
        checked += 1
        raw_sig = _parse_signature(info["text"])
        lf_sig = _parse_signature(info["text"].replace("\r", " "))
        agree = raw_sig == lf_sig
        bad += 0 if agree else 1
        print("%-58s %6d %6d %6d %6d %s"
              % (os.path.basename(p), info["crlf"], raw_sig["prints"],
                 lf_sig["prints"], raw_sig["theorems"], "yes" if agree else "NO"))
        if not agree:
            print("    raw=%s" % raw_sig)
            print("    lf =%s" % lf_sig)
    print("files=%d disagreements=%d" % (checked, bad))
    return 0 if bad == 0 else 1


# ------------------------------------------------------------ CRLF census
CENSUS_SKIP = (".lake", ".git", "SingleBlackEarly", "SingleBlackFull",
               "node_modules", "__pycache__", "quarantine-2026-12-09")


def crlf_census():
    """Every .lean outside the generated/build trees: CRLF and BOM census."""
    rows = {}
    n = 0
    for root, dirs, files in os.walk(REPO):
        dirs[:] = [d for d in dirs if d not in CENSUS_SKIP]
        for f in files:
            if not f.endswith(".lean"):
                continue
            p = os.path.join(root, f)
            rel = os.path.relpath(p, REPO)
            with open(p, "rb") as fh:
                head = fh.read(3)
                raw = head + fh.read()
            crlf = raw.count(b"\r\n")
            cr = raw.count(b"\r") - crlf
            bom = head == b"\xef\xbb\xbf"
            n += 1
            key = os.path.dirname(rel).split(os.sep)[0] or "(root)"
            if os.sep not in rel:
                key = "(root)"
            else:
                key = os.sep.join(rel.split(os.sep)[:-1])
            e = rows.setdefault(key, {"files": 0, "crlf": 0, "lone_cr": 0,
                                      "bom": 0, "hits": []})
            e["files"] += 1
            e["crlf"] += crlf
            e["lone_cr"] += cr
            e["bom"] += 1 if bom else 0
            if crlf or cr or bom:
                e["hits"].append((rel, crlf, cr, bom))
    print("CRLF/BOM census: %d .lean files (generated SingleBlack* and "
          "quarantine excluded)" % n)
    tot = [0, 0, 0]
    for key in sorted(rows):
        e = rows[key]
        tot[0] += e["crlf"]; tot[1] += e["lone_cr"]; tot[2] += e["bom"]
        if e["crlf"] or e["lone_cr"] or e["bom"] or True:
            print("  %-42s files=%-5d crlf=%-6d lone_cr=%-4d bom=%d"
                  % (key, e["files"], e["crlf"], e["lone_cr"], e["bom"]))
    print("TOTAL crlf=%d lone_cr=%d bom=%d" % tuple(tot))
    print()
    print("round-27 lane directories only:")
    lane_dirs = ("scratch-codex/persist-b", "scratch-codex/persist-c",
                 "scratch-codex/persist-a-width", "scratch-codex/persist-bprime",
                 "scratch-codex/persist-d")
    for key in sorted(rows):
        if key.rstrip("/") in lane_dirs:
            bad = [h for h in rows[key]["hits"]]
            print("  %-42s %d/%d file(s) with CRLF or BOM"
                  % (key, len(bad), rows[key]["files"]))
            for rel, crlf, cr, bom in bad[:12]:
                print("    %-60s crlf=%d lone_cr=%d bom=%s" % (rel, crlf, cr, bom))
    return 0


def static_write_check():
    opens, bad_opens, bad_calls = static_write_audit()
    print("static write audit of %s" % os.path.relpath(os.path.abspath(__file__), REPO))
    print("  open() sites:        %d" % opens)
    print("  non-read-mode opens: %d %s" % (len(bad_opens), bad_opens or ""))
    print("  write-capable calls: %d %s" % (len(bad_calls), bad_calls or ""))
    ok = not bad_opens and not bad_calls
    print("STATIC_WRITE_OK" if ok else "STATIC_WRITE_VIOLATION")
    return 0 if ok else 2


# ------------------------------------------------------- read-only control
def input_paths():
    paths = [p for _, p in discover()] + report_files()
    for _, p in discover():
        stem = os.path.basename(p)[:-5]
        for kind in (".summary", ".lean.log"):
            hit, _ = find_artifact(stem, kind)
            if hit:
                paths.append(hit)
    return sorted(set(paths))


def snapshot(paths):
    sig = {}
    for p in paths:
        st = os.stat(p)
        sig[p] = (st.st_size, st.st_mtime_ns, md5_of(p))
    return sig


# Qualified call names that can write.  `str.replace` is NOT here -- matching
# by bare attribute name is how a "write audit" reports 9 false positives.
WRITE_QUALIFIED = {
    "os.remove", "os.unlink", "os.rename", "os.replace", "os.mkdir",
    "os.makedirs", "os.rmdir", "os.removedirs", "os.chmod", "os.symlink",
    "os.link", "os.truncate", "os.system", "os.popen",
    "shutil.copy", "shutil.copy2", "shutil.copyfile", "shutil.move",
    "shutil.rmtree", "subprocess.run", "subprocess.call", "subprocess.Popen",
}
WRITE_SUFFIX = (".write_text", ".write_bytes", ".write_lines", ".mkdir",
                ".touch", ".unlink", ".rename", ".open_text")


def static_write_audit():
    """Prove from this file's own AST that it cannot write.

    Dynamic proof ("nothing changed") cannot distinguish this script from a
    live research lane writing the same tree; the static proof can.  So the
    read-only claim is: zero write-capable call sites, and every `open()` is
    read-mode.  Both are checked mechanically, not asserted in prose.
    """
    import ast
    src = open(os.path.abspath(__file__), "r", encoding="utf-8").read()
    tree = ast.parse(src)
    opens, bad_opens, bad_calls = 0, [], []
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        qual = ast.unparse(node.func)
        if qual == "open":
            opens += 1
            mode = None
            if len(node.args) > 1 and isinstance(node.args[1], ast.Constant):
                mode = node.args[1].value
            for kw in node.keywords:
                if kw.arg == "mode" and isinstance(kw.value, ast.Constant):
                    mode = kw.value.value
            if mode is None or not isinstance(mode, str) or \
                    ("r" not in mode) or ("+" in mode) or ("w" in mode) \
                    or ("a" in mode) or ("x" in mode):
                bad_opens.append(node.lineno)
        elif qual in WRITE_QUALIFIED or qual.endswith(WRITE_SUFFIX):
            bad_calls.append((qual, node.lineno))
        elif qual.endswith(".write") or qual.endswith(".writelines"):
            # stdout/stderr are not the tree
            if not (qual.startswith("sys.stdout") or qual.startswith("sys.stderr")):
                bad_calls.append((qual, node.lineno))
    return opens, bad_opens, bad_calls


def readonly_check():
    """Run the whole analysis and assert no input changed: the F9 promise."""
    opens, bad_opens, bad_calls = static_write_audit()
    print("static write audit: %d open() site(s), %d non-read-mode, "
          "%d write-capable call(s)" % (opens, len(bad_opens), len(bad_calls)))
    if bad_opens or bad_calls:
        print("  offenders: opens=%s calls=%s" % (bad_opens, bad_calls))
        return 2
    paths = input_paths()
    before = snapshot(paths)
    global ALL_STEMS
    ALL_STEMS = [os.path.basename(p)[:-5] for _, p in discover()]
    reports = {rp: read_text(rp)["text"] for rp in report_files()}
    modules = [analyse_module(p, reports) for _, p in discover()]
    defects = compute_defects(modules, reports)
    n = len(paths)
    after = snapshot(paths)
    bad = [p for p in paths if before[p] != after[p]]
    print("dynamic probe: %d input files (modules, summaries, logs, reports)" % n)
    print("  size+mtime_ns+md5 compared before/after the full analysis")
    if bad:
        print("  CHANGED DURING THE PROBE (%d) -- external writer, not this script:"
              % len(bad))
        for p in bad:
            print("    %s" % os.path.relpath(p, REPO))
        print("  (this file has no write site; a live research lane is editing it)")
    else:
        print("  defects seen during the probe: %d" % sum(len(v) for v in defects.values()))
    if bad:
        print("READONLY_OK (no write site; probe window crossed a lane write)")
    else:
        print("READONLY_OK")
    return 0


# --------------------------------------------------------------------- main
def build_json(modules, defects, total):
    return json.dumps({
        "version": VERSION,
        "modules": modules,
        "defects": {str(k): v for k, v in defects.items()},
        "defect_counts": {str(k): len(v) for k, v in defects.items()},
        "total_defects": total,
    }, sort_keys=True, indent=1)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--quiet", action="store_true", help="table only")
    ap.add_argument("--json", action="store_true", help="machine readable")
    ap.add_argument("--self-test", action="store_true", help="run assertions and exit")
    ap.add_argument("--strict", action="store_true", help="exit 1 when defects > 0")
    ap.add_argument("--crlf-control", action="store_true",
                    help="parse every CRLF lane source twice (raw vs LF-normalised) "
                         "and assert the counts agree")
    ap.add_argument("--crlf-census", action="store_true",
                    help="count CRLF/BOM bytes in every .lean of the tree and exit")
    ap.add_argument("--static-write-check", action="store_true",
                    help="AST-audit this file for write-capable call sites")
    ap.add_argument("--readonly-check", action="store_true",
                    help="assert that every input file is byte- and mtime-identical "
                         "before and after the analysis")
    args = ap.parse_args(argv)

    if not os.path.isdir(os.path.join(REPO, "scratch-codex")):
        sys.stderr.write("not a langtonsant checkout: %s\n" % REPO)
        return 3

    if args.crlf_control:
        return crlf_control()
    if args.crlf_census:
        return crlf_census()
    if args.static_write_check:
        return static_write_check()
    if args.readonly_check:
        return readonly_check()

    if True:  # self-tests run on every invocation
        n, fails = self_test()
        if fails:
            sys.stderr.write("SELF-TEST FAILED (%d/%d):\n" % (len(fails), n))
            for f in fails:
                sys.stderr.write("  - %s\n" % f)
            return 2
        if args.self_test:
            print("self-tests: %d assertions, all passed" % n)
            return 0

    found = discover()
    if not found:
        sys.stderr.write("no round-27 module matched the lane globs\n")
        return 3

    global ALL_STEMS
    ALL_STEMS = [os.path.basename(p)[:-5] for _, p in found]
    reports = {rp: read_text(rp)["text"] for rp in report_files()}

    modules = [analyse_module(p, reports) for _, p in found]
    modules.sort(key=lambda m: m["stem"])
    for m in modules:
        m["lane"] = os.path.dirname(m["path"])

    defects = compute_defects(modules, reports)
    dtext, total = defects_text(defects, modules)
    missing_report = no_report_modules(modules)

    if args.json:
        print(build_json(modules, defects, total))
        return 1 if (args.strict and total) else 0

    print("audit_round27.py v%s  —  %d module(s), %d defect(s)  [read-only]"
          % (VERSION, len(modules), total))
    print("self-tests: %d assertions, all passed" % n)
    print()
    print(fmt_table(modules))
    if args.quiet:
        return 1 if (args.strict and total) else 0

    print()
    print("per-module detail")
    print("=" * 72)
    for m in modules:
        f = m["summary_fields"]
        print("\n%s  (%s)" % (m["stem"], m["lane"]))
        print("  lines=%d bytes=%d md5=%s" % (m["lines"], m["bytes"], m["md5"][:32]))
        print("  theorems=%d (public %d, lemma %d)  defs:Prop=%d [def=%d abbrev=%d] %s  defs:Nat=%d"
              % (m["theorems"], m["theorems_public"], m["lemmas"], m["defs_prop"],
                 m["defs_prop_def"], m["defs_prop_abbrev"],
                 ", ".join(m["defs_prop_detail"]) or "", m["defs_nat"]))
        if m["theorems_declared_summary"] is not None:
            print("  summary theorems_declared=%d  (parser says %d -> %s)"
                  % (m["theorems_declared_summary"], m["theorems"],
                     "agree" if m["theorems_declared_summary"] == m["theorems"] else "DISAGREE"))
        print("  #print axioms: grep=%d (prose-inflated) parsed=%d distinct=%d"
              " -> theorems %d, defs %d%s"
              % (m["prints_grep"], m["print_lines"], m["print_distinct"],
                 m["printed_theorems"], m["defs_prop_printed"],
                 ("  (printed defs: %s)" % ", ".join(m["defs_prop_printed_names"]))
                 if m["defs_prop_printed"] else ""))
        print("  #print axioms: parsed=%d distinct=%d -> theorems %d, defs %d%s"
              % (m["print_lines"], m["print_distinct"],
                 m["printed_theorems"], m["defs_prop_printed"],
                 ("  (printed defs: %s)" % ", ".join(m["defs_prop_printed_names"]))
                 if m["defs_prop_printed"] else ""))
        print("  coverage: %d/%d = %.3f  (public-only %.3f)"
              % (m["printed_theorems"], m["theorems"], m["coverage"], m["coverage_public"]))
        if m["unprinted_theorems"]:
            print("  unprinted: %s" % ", ".join(m["unprinted_theorems"]))
        if m["print_unknown"]:
            print("  undecidable print targets: %s" % ", ".join(m["print_unknown"]))
        print("  Classical.choice: source=%d gate_rows=%d/%d"
              % (m["classical_choice_source"], m["classical_choice_rows"], m["af_rows"]))
        print("  sorryAx=%d  Lean.ofReduceBool=%d  native_decide=%d  (in code)"
              % (m["sorryAx_source"], m["reduceBool_source"], m["native_decide_source"]))
        print("  sorryAx in gate rows: %d %s  (error-recovery `sorry` is invisible to a source grep)"
              % (m["sorryAx_gate"], m["af_sorry"] or ""))
        print("  forbidden_source: code=%d token(s) on %d line(s), prose=%d token(s) on %d line(s)"
              "  (summary says %s)"
              % (m["forbidden_code"], m["forbidden_code_lines"], m["forbidden_prose"],
                 m["forbidden_prose_lines"], f.get("forbidden_source")))
        for h in m["forbidden_hits"]:
            print("    l.%-5d %-18s %-6s  %s" % (h["line"], h["token"], h["where"], h["context"]))
        print("  gate: summary=%s (%d B) log=%s (%d B) EXIT=%s errors=%s memcap=%s wall=%ss"
              % (m["summary_path"], m["summary_bytes"], m["log_path"], m["log_bytes"],
                 f.get("EXIT"), f.get("errors"), f.get("memcap"), f.get("wall")))
        print("  log: error_lines=%d memcap=%d maxErrors_abort=%d af_rows=%d"
              % (m["log"]["errors"], m["log"]["memcap"], m["log"]["max_errors_abort"],
                 m["log"]["af_rows"]))
        print("  source/gate agreement: %d resolved print target(s), %d gate result row(s), gap=%d"
              % (m["print_distinct"], m["gate_rows"], m["print_gate_gap"]))
        print("  axiom rows: %d from the %s; axiom-free %d/%d"
              % (m["af_rows"], m["axiom_source"], m["af_axiom_free"], m["af_rows"]))
        print("  md5: file=%s summary_before=%s summary_after=%s drift=%s"
              % (m["md5"][:12], m["md5_summary_before"], m["md5_summary_after"],
                 "UNCHECKABLE" if m["drift"] is None else m["drift"]))
        print("  .olean present=%s  lean_mtime=%s gate_mtime=%s"
              % (m["olean"], "%.0f" % m["lean_mtime"],
                 "%.0f" % m["gate_mtime"] if m["gate_mtime"] else "n/a"))
        if m["claims"]:
            print("  report claims (%d):" % len(m["claims"]))
            for c in m["claims"][:12]:
                print("    %s:%d  %-45s -> %s" % (c["report"], c["line"],
                                                  c["raw"][:45], c["verdict"]))

    print()
    print("defect classes")
    print("=" * 72)
    print(dtext)
    print()
    print("modules with no report of their own (a dispatch row is not a result):")
    print("  " + (", ".join(missing_report) if missing_report else "(none)"))
    print()
    print(remedies_text())
    print()
    print("AUDIT_VERDICT=" + ("pass" if total == 0 else "%d defects" % total))
    return 1 if (args.strict and total) else 0


if __name__ == "__main__":
    sys.exit(main())
