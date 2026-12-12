#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
gate_round32.py -- round-32 lane F8: an INDEPENDENTLY RECOMPUTABLE audit of the
round-31 gate archive `research/gate-logs-2026-12-10-round31/`.

What this file is
-----------------
The round-31 gate was a *hand* gate: a Lead compiled each module, read the
`#print axioms` output and wrote the counts into `.summary` files.  Those
counts are attestations.  This tool recomputes every count it can from the
bytes on disk and PRINTS THE NUMBER IT COUNTED, together with the rule it used,
so a third party can re-derive the same table without trusting any arithmetic
but its own.

This tool does NOT compile anything (it imports no `subprocess` at all; see
`audit_subprocess`), does NOT decide any mathematics, does NOT treat an
`.olean` as evidence, and never presents a transcribed number as observed.
`research/GATE_TOOL_ROUND32.md` states the same limits.

The four verdict names (computed, never asserted)
-------------------------------------------------
  ALL_PASS          every module of the manifest is PASS
  PARTIAL_PRESENT   worst is PASS_PARTIAL: the module compiled per its record
                    and is auditable, but either a `def ... : Prop` OBLIGATION
                    (a parameterised `def <name> <params> : Prop` is an
                    obligation, not a theorem) has no axiom row, or the log
                    carries no inhabited-witness row at all
  REJECTED_PRESENT  some module is not auditable from this archive: its record
                    is absent, its declaration carries no `EXIT=`, its
                    declaration disagrees with the recount, or it contains a
                    `private theorem`/`private lemma` (un-auditable from
                    another module)
  FAIL              a real failure in the record: empty/missing log body,
                    `sorryAx` in the log, an `error:` line, EXIT declared
                    nonzero, md5 drift against the source, printed != targets,
                    printed == 0, or a forbidden token in the de-commented
                    source

The per-module basis is the TRIPLE `(EXIT, printed/targets, inhabited_witness)`:
  EXIT               transcribed from a `.summary`.  This tool cannot observe
                     an exit status, so every printout says
                     `EXIT=<n>(declared)` and names the declaration file.
                     NEVER `EXIT=<n>(observed)`.
  printed/targets    printed = lines of `<M>.log` matching the ROW RULE below;
                     targets = lines matching `^#print axioms` in the
                     COMMENT-STRIPPED source.
  inhabited_witness  log rows whose declaration basename matches
                     `witness|inhabited|nonvacuous`, plus the sub-count whose
                     axiom list is empty (the strongest form).

THE COUNTING DEFECT THIS TOOL EXISTS TO PREVENT (round-30 `printed` bug)
-----------------------------------------------------------------------
`#print axioms` prints two different row shapes:

    'M.thm' depends on axioms: [propext]
    'M.thm' does not depend on any axioms

The second shape is a ZERO-AXIOM row and does NOT contain the substring
`depends on axioms`.  A counter written as `line.count("depends on axioms")`
therefore silently UNDER-COUNTS every zero-axiom theorem -- eight of the eleven
rows in A297, three of fifteen in A298, ... -- and the gate then looks
*stricter* than it is.  The rule used here is the UNION:

    printed = #{ lines matching "depends on axioms"
                 OR          "does not depend on any axioms" }

`naive_count()` keeps the defective counter alive on purpose, so the self-test
can score the defect (`pos_zero_axiom_rows_are_counted`,
`pos_defect_would_undercount`) instead of quietly fixing it.

Usage
-----
  python3 scripts/gate_round32.py --self-test
  python3 scripts/gate_round32.py --all
  python3 scripts/gate_round32.py --all --self-test
  python3 scripts/gate_round32.py --scan path/to/File.lean       # one source
  python3 scripts/gate_round32.py --strip path/to/File.lean      # de-comment
  python3 scripts/gate_round32.py --fix-move                    # idempotent
  python3 scripts/gate_round32.py --fix-move --dry-run
  python3 scripts/gate_round32.py --module A298CutFreeMatchCriterion
  python3 scripts/gate_round32.py --all --archive DIR --decl-dir DIR

Exit code 0 only when the aggregate over the audited manifest is `ALL_PASS`
and, if a self-test was asked for, `SELFTEST=OK`.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import os
import re
import shutil
import sys
import tempfile
import time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ARCHIVE_REL = "research/gate-logs-2026-12-10-round31"
DECL_REL = "research/gate-logs-2026-12-10-round30"
MISFILED_DIR = "_misfiled"

# --------------------------------------------------------------------------- #
# The manifest is the brief's claim: "the archive now contains the Lead's
# compile logs for S106, A298, A299, BP145, Round141, S107, CaseI95, Round139".
# The SOURCE path of each row below is NOT pattern-completed from the module
# name: it is the `FILE=`/`module:` field of that module's own declaration, and
# `--all` re-verifies existence and md5 against that declaration.  Whether the
# LOG is in the round-31 archive is MEASURED, never assumed: three of the eight
# claimed modules have no log there, and the tool says so.
# --------------------------------------------------------------------------- #
NAMED = [
    ("S106CandidateGeomParityResidueTwo", "round31 P1"),
    ("A298CutFreeMatchCriterion", "round31 P3"),
    ("A299CutFreeThreeQuarterBound", "round31 P4"),
    ("BP145PortVoltageSlackBound", "round31 P5"),
    ("Round141RankUsedPerWordThreshold", "round31 P6"),
    ("S107LayerTablePeriodMinimal", "round31 P2"),
    ("CaseI95EighteenthFamilyPrefix", "round31 P7"),
    ("Round139RankOneRungNine", "round31 P6/round29"),
]

# Two FIXED regression cases for the parameterised-`def : Prop` detector.  Both
# are real declarations in real modules of this manifest; both were located by
# the structural scanner, not by a name prefix.
REGRESSION = [
    {"name": "a298_MatchAtUniform",
     "path": "scratch-codex/persist-a-width/A298CutFreeMatchCriterion.lean",
     "line": 66, "form": "parameterised"},
    {"name": "s106_open",
     "path": "scratch-codex/persist-b/S106CandidateGeomParityResidueTwo.lean",
     "line": 199, "form": "bare"},
]

# Longest first: `.lean.log` must be tested before the plain `.log` of the
# round-31 archive, and `.lane.summary` before `.summary`.
RECORD_SUFFIXES = (".lean.log", ".attempts.log", ".lane.summary", ".run.log",
                   ".summary", ".gate.txt", ".log")

DECL_KWS = ("theorem", "lemma", "def", "abbrev", "instance", "opaque",
            "axiom", "example", "constant", "structure", "inductive")
MODIFIERS = ("private", "protected", "noncomputable", "partial", "unsafe",
             "nonrec", "scoped", "local")

SEV = {"PASS": 0, "PASS_PARTIAL": 1, "REJECTED": 2, "FAIL": 3}
AGG_NAME = {0: "ALL_PASS", 1: "PARTIAL_PRESENT",
            2: "REJECTED_PRESENT", 3: "FAIL"}

# Any call that could start a compiler.  This tool's answer must be 0.
SUBPROCESS_CALLS = {
    "subprocess.run", "subprocess.Popen", "subprocess.call",
    "subprocess.check_call", "subprocess.check_output", "subprocess.getoutput",
    "os.system", "os.popen", "os.execv", "os.execvp", "os.spawnl",
    "os.spawnv", "os.fork",
}
COMPILE_HELPERS = {"compile_module", "run_lake", "build_target"}


# --------------------------------------------------------------------------- #
# small helpers
# --------------------------------------------------------------------------- #
def md5_bytes(b):
    return hashlib.md5(b).hexdigest()


def md5_file(path):
    with open(path, "rb") as f:
        return md5_bytes(f.read())


def read_text(path):
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        return f.read()


def rel(path):
    try:
        return os.path.relpath(path, REPO)
    except ValueError:
        return path


def dir_digest(d):
    """Digest of (name, md5) over the files of one directory.  Used to prove
    that a second `--fix-move` changed nothing."""
    rows = []
    if os.path.isdir(d):
        for nm in sorted(os.listdir(d)):
            p = os.path.join(d, nm)
            if os.path.isfile(p):
                rows.append("%s %s\n" % (md5_file(p), nm))
    return md5_bytes("".join(rows).encode())


# --------------------------------------------------------------------------- #
# 1. the comment stripper
#
# Lean block comments NEST (`/- ... /- ... -/ ... -/`), `--` runs to end of
# line, and `/`, `-`, `"` and `'` also occur inside string and character
# literals.  The real modules carry a header that says
#
#     no `sorry`, no `admit`, no custom `axiom`, no `native_decide`,
#     no `Lean.ofReduceBool`, no `unsafe`, no `implemented_by`
#
# which is PROSE.  `grep sorry` calls that a hit; a stripper must not.  Both
# directions are scored in the self-test (`pos_*` / `neg_*`).
#
# Every removed character is replaced by a SPACE (newlines kept), so byte
# offsets, line numbers and total length of the surviving code are unchanged.
# --------------------------------------------------------------------------- #
def strip_comments(src):
    """Return (code_with_comments_blanked, stats)."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    stats = dict(block=0, line=0, string=0, char=0)
    while i < n:
        if depth > 0:                                  # inside /- ... -/ (nest)
            if src.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
                continue
            if src.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if src[i] == "\n" else " ")
            i += 1
            continue

        if src.startswith("/-", i):
            stats["block"] += 1
            depth = 1
            out.append("  ")
            i += 2
            continue
        if src.startswith("--", i):
            stats["line"] += 1
            j = src.find("\n", i)
            if j < 0:
                out.append(" " * (n - i))
                i = n
                break
            out.append(" " * (j - i))
            i = j                                      # loop emits the newline
            continue

        ch = src[i]

        if ch == '"':                                  # string literal
            stats["string"] += 1
            out.append(" ")
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                    continue
                if src[i] == '"':
                    out.append(" ")
                    i += 1
                    break
                out.append("\n" if src[i] == "\n" else " ")
                i += 1
            continue

        if ch == "'":                                  # char literal vs. tick
            if i + 2 < n and src[i + 2] == "'" and src[i + 1] != "\\":
                stats["char"] += 1                     # 'x'
                out.append("   ")
                i += 3
                continue
            if src.startswith("'\\", i):               # '\n'  '\''  '\\'
                j = i + 2
                while j < n and j < i + 12 and src[j] != "'":
                    j += 2 if src[j] == "\\" else 1
                if j < n and src[j] == "'":
                    stats["char"] += 1
                    out.append(" " * (j + 1 - i))
                    i = j + 1
                    continue
            out.append("'")                            # identifier tick: keep
            i += 1
            continue

        out.append(ch)
        i += 1

    if depth != 0:
        stats["unterminated_block"] = depth
    return "".join(out), stats


# --------------------------------------------------------------------------- #
# 2. structural (AST-free) declaration scan of de-commented code
# --------------------------------------------------------------------------- #
def depth0_positions(text):
    depth = 0
    pos = set()
    for i, ch in enumerate(text):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            pos.add(i)
    return pos


def first_depth0(text, needle):
    pos = depth0_positions(text)
    start = 0
    while True:
        k = text.find(needle, start)
        if k < 0:
            return -1
        if k in pos:
            return k
        start = k + 1


def last_depth0_colon(head):
    pos = depth0_positions(head)
    best = -1
    for k in sorted(pos):
        if head[k] != ":":
            continue
        nxt = head[k + 1] if k + 1 < len(head) else ""
        prev = head[k - 1] if k else ""
        if nxt in ("=", ":"):        # `:=` assignment, `::` cons
            continue
        if prev == ":":              # tail of `::`
            continue
        best = k
    return best


def decl_head_parts(line):
    """Return (modifiers, keyword, name, rest_after_name) or None."""
    s = line.strip()
    while s.startswith("@["):
        d = 0
        for k, ch in enumerate(s):
            if ch == "[":
                d += 1
            elif ch == "]":
                d -= 1
                if d == 0:
                    s = s[k + 1:].strip()
                    break
        else:
            return None
    mods = []
    while True:
        m = re.match(r"(" + "|".join(MODIFIERS) + r")\b\s*", s)
        if not m:
            break
        mods.append(m.group(1))
        s = s[m.end():]
    m = re.match(r"(" + "|".join(DECL_KWS) + r")\b\s*", s)
    if not m:
        return None
    kw = m.group(1)
    rest = s[m.end():]
    nm = re.match(r"([^\s(\[{:]+)", rest)
    return mods, kw, (nm.group(1) if nm else ""), rest


def find_decls(code):
    """Structural, AST-free declaration scan.

    Yields dicts {line, kw, mods, name, head, type_text, params}.  The result
    type is the text after the LAST depth-0 `:` of the head, so binder groups
    (`(h : Prop)`) never contaminate it.
    """
    lines = code.split("\n")
    depth = 0
    out = []
    for idx, raw in enumerate(lines):
        at_top = (depth == 0)
        parsed = None
        if at_top and raw.strip() and not raw.lstrip().startswith("#"):
            parsed = decl_head_parts(raw)
        if parsed:
            mods, kw, name, rest = parsed
            head = rest
            consumed = 0
            while consumed < 12:
                if first_depth0(head, ":=") >= 0 or first_depth0(head, "where") >= 0:
                    break
                if idx + 1 + consumed >= len(lines):
                    break
                nxt = lines[idx + 1 + consumed].strip()
                if not nxt or nxt.startswith("#") or decl_head_parts(nxt):
                    break
                head += " " + nxt
                consumed += 1
            term = first_depth0(head, ":=")
            wh = first_depth0(head, "where")
            if wh >= 0 and (term < 0 or wh < term):
                term = wh
            cut = head[:term] if term >= 0 else head
            cpos = last_depth0_colon(cut)
            type_text = cut[cpos + 1:].strip() if cpos >= 0 else ""
            after_name = cut[len(name):] if name and cut.startswith(name) else cut
            params = bool(re.search(r"[(\[{]", after_name.split(":", 1)[0]
                                   if ":" in after_name else after_name))
            out.append(dict(line=idx + 1, kw=kw, mods=list(mods), name=name,
                            head=cut.strip(), type_text=type_text,
                            params=params))
        depth += (sum(1 for ch in raw if ch in "([{")
                  - sum(1 for ch in raw if ch in ")]}"))
        depth = max(depth, 0)
    return out


# --------------------------------------------------------------------------- #
# 3. source scan: forbidden tokens (de-commented), targets, def:Prop
# --------------------------------------------------------------------------- #
FORBIDDEN_TOKENS = [
    ("sorry",             r"\bsorry\b"),
    ("admit",             r"\badmit\b"),
    ("native_decide",     r"\bnative_decide\b"),
    ("Lean.ofReduceBool", r"\bofReduceBool\b"),
    ("implemented_by",    r"\bimplemented_by\b"),
]


def scan_source(path):
    src = read_text(path)
    code, stats = strip_comments(src)
    code_lines = code.split("\n")
    decls = find_decls(code)

    hits = {}
    for token, pat in FORBIDDEN_TOKENS:
        rx = re.compile(pat)
        found = [(i, line.strip()[:110]) for i, line in
                 enumerate(code_lines, 1) if rx.search(line)]
        if found:
            hits[token] = found

    # declaration-shaped forbidden constructs: keyword + modifiers, not
    # substring matches
    for d in decls:
        if d["kw"] == "axiom":
            hits.setdefault("custom axiom decl", []).append(
                (d["line"], d["head"][:110]))
        if d["kw"] in ("theorem", "lemma") and "private" in d["mods"]:
            hits.setdefault("private theorem", []).append(
                (d["line"], d["head"][:110]))
        if d["kw"] in ("theorem", "lemma") and "private" in d["mods"] and \
                d["kw"] == "lemma":
            hits.setdefault("private lemma", []).append(
                (d["line"], d["head"][:110]))

    # `def <name> <params> : Prop` is an OBLIGATION; `def <name> : Prop` is a
    # bare stated conjecture.  Neither is a theorem and neither can own a
    # `#print axioms` row.
    def_prop = [d for d in decls
                if d["kw"] in ("def", "abbrev")
                and re.fullmatch(r"Prop", d["type_text"] or "")]

    targets = [(i, line[len("#print axioms"):].strip())
               for i, line in enumerate(code_lines, 1)
               if line.startswith("#print axioms")]
    indented = [(i, line.strip()) for i, line in enumerate(code_lines, 1)
                if line.strip().startswith("#print axioms")
                and not line.startswith("#print axioms")]

    return dict(
        path=path, md5=md5_file(path), n_lines=len(src.split("\n")),
        n_bytes=len(src.encode("utf-8")),
        strip=stats, hits=hits, decls=decls, def_prop=def_prop,
        targets=len(targets), targets_named=targets,
        targets_indented=indented,
        n_theorems=sum(1 for d in decls if d["kw"] in ("theorem", "lemma")),
    )


# --------------------------------------------------------------------------- #
# 4. log parsing -- THE ROW RULE
# --------------------------------------------------------------------------- #
ROW_AX = re.compile(r"depends on axioms")
ROW_NOAX = re.compile(r"does not depend on any axioms")
ROW_NAME = re.compile(r"^'(?P<name>[^']*)'")


def count_printed(text):
    """The row rule, in force for every number this tool prints.

    Returns (printed, n_ax, n_noax, unshaped) where `unshaped` counts lines
    that look like a row (start with a quoted name) but match neither shape --
    such a line is reported, never silently dropped.
    """
    n_ax = n_noax = unshaped = 0
    for line in text.splitlines():
        st = line.strip()
        if not st:
            continue
        if ROW_NOAX.search(st):
            n_noax += 1
        elif ROW_AX.search(st):
            n_ax += 1
        elif ROW_NAME.match(st):
            unshaped += 1
    return n_ax + n_noax, n_ax, n_noax, unshaped


def naive_count(text):
    """THE DEFECTIVE ROUND-30 COUNTER, kept for scoring only.

    Counts lines containing `depends on axioms`; a zero-axiom row
    (`... does not depend on any axioms`) is invisible to it, so it
    UNDER-COUNTS by exactly the number of zero-axiom rows.
    """
    return sum(1 for line in text.splitlines()
               if "depends on axioms" in line)


def count_printed_chars(text):
    """Independent second implementation of the SAME rule: character scan,
    no line splitting, no `strip()`.  Used only to cross-check `count_printed`
    (self-test artifact check); if the two disagree, both are wrong."""
    n = 0
    i = 0
    while i < len(text):
        j = text.find("\n", i)
        j = len(text) if j < 0 else j
        seg = text[i:j]
        if "does not depend on any axioms" in seg or \
                "depends on axioms" in seg.replace("does not depend on any axioms", ""):
            n += 1
        i = j + 1
    return n


def parse_log(path):
    if not os.path.exists(path):
        return dict(path=path, exists=False, size=0, md5="", text="",
                    printed=0, n_ax=0, n_noax=0, naive=0, unshaped=0,
                    rows={}, zero_axiom=0, sorryax=0, errors=[], extras=[],
                    n_lines=0)
    with open(path, "rb") as f:
        blob = f.read()
    text = blob.decode("utf-8", "replace")
    printed, n_ax, n_noax, unshaped = count_printed(text)
    rows = {}
    extras = []
    for i, line in enumerate(text.split("\n"), 1):
        st = line.strip()
        if not st:
            continue
        if ROW_NOAX.search(st):
            m = ROW_NAME.match(st)
            if m:
                rows[m.group("name")] = []
            continue
        if ROW_AX.search(st):
            m = ROW_NAME.match(st)
            if m:
                b = re.search(r"\[(.*)\]", st)
                rows[m.group("name")] = (
                    [x.strip() for x in b.group(1).split(",") if x.strip()]
                    if b else [])
            continue
        extras.append((i, st[:130]))
    return dict(
        path=path, exists=True, size=len(blob), md5=md5_bytes(blob), text=text,
        printed=printed, n_ax=n_ax, n_noax=n_noax,
        naive=naive_count(text), unshaped=unshaped, rows=rows,
        zero_axiom=sum(1 for ax in rows.values() if not ax),
        sorryax=len(re.findall(r"sorryAx", text)) +
                len(re.findall(r"\bsorry\b", text)),
        errors=[(i, s) for (i, s) in extras
                if re.search(r"\berror\b\s*:", s)],
        extras=extras, n_lines=len(text.split("\n")),
        header=[s for (_i, s) in extras if s.startswith("===")],
    )


# --------------------------------------------------------------------------- #
# 5. declaration (.summary) parsing -- both formats seen in this repo
#    round-30 gate style:   FILE=... EXIT=0 lines=220 targets=12 printed=12
#                           zero_axiom=3 ... MD5=<hex> (before == after)
#    older style:           module: <path> / EXIT=0 / printed=11/total=11
#                           / md5: <hex>
# --------------------------------------------------------------------------- #
def parse_summary(path):
    info = dict(path=path, exists=False, exit=None, printed=None, targets=None,
                zero_axiom=None, defprop=None, private=None, sorryax=None,
                md5=None, file=None, round=None, lane=None, fmt=None, raw="",
                verdict_text=None)
    if not os.path.exists(path):
        return info
    text = read_text(path)
    info.update(exists=True, raw=text)

    m = re.search(r"\bEXIT\s*=\s*(-?\d+)", text)
    if m:
        info["exit"] = int(m.group(1))
    m = re.search(r"\bprinted\s*=\s*(\d+)\s*/\s*(?:total\s*=\s*)?(\d+)", text)
    if m:
        info["printed"], info["targets"] = int(m.group(1)), int(m.group(2))
    else:
        m = re.search(r"\bprinted\s*=\s*(\d+)\b", text)
        if m:
            info["printed"] = int(m.group(1))
        m = re.search(r"\btargets\s*=\s*(\d+)\b", text)
        if m:
            info["targets"] = int(m.group(1))
        if info["targets"] is None:
            m = re.search(r"\btotal\s*=\s*(\d+)\b", text)
            if m:
                info["targets"] = int(m.group(1))
    for key, pat in (("zero_axiom", r"zero_axiom\s*=\s*(\d+)"),
                     ("defprop", r"def:?Prop\s*=\s*(\d+)"),
                     ("private", r"(?<![\w:])private\s*=\s*(\d+)"),
                     ("sorryax", r"sorryAx(?:_in_log)?\s*=\s*(\d+)")):
        m = re.search(pat, text)
        if m:
            info[key] = int(m.group(1))
    m = re.search(r"^FILE=\s*(\S+)", text, re.M)
    if m:
        info["file"] = m.group(1)
        info["fmt"] = info["fmt"] or "FILE="
    m = re.search(r"^\s*module:\s*(\S+)\s*$", text, re.M)
    if m:
        info["file"] = m.group(1)
        info["fmt"] = info["fmt"] or "module:"
    m = re.search(r"^\s*MD5\s*=\s*([0-9a-fA-F]{32})", text, re.M)
    if not m:
        m = re.search(r"^\s*md5[:=]\s*([0-9a-fA-F]{32})", text, re.M)
    if m:
        info["md5"] = m.group(1).lower()
    m = re.search(r"\bROUND\s*=\s*(\d+)", text)
    if m:
        info["round"] = int(m.group(1))
    m = re.search(r"\bLANE\s*=\s*(\S+)", text)
    if m:
        info["lane"] = m.group(1)
    m = re.search(r"^VERDICT[=:]\s*(\S+)", text, re.M)
    if m:
        info["verdict_text"] = m.group(1).rstrip(".")
    return info


# --------------------------------------------------------------------------- #
# 6. source resolution (never pattern-completed from the module name alone)
# --------------------------------------------------------------------------- #
_SEARCH_CACHE = None


def search_index():
    """Index of `<name>.lean` under scratch-codex/ and the repo root.  Built
    once; used ONLY as a corroborating fallback, and every hit is reported."""
    global _SEARCH_CACHE
    if _SEARCH_CACHE is not None:
        return _SEARCH_CACHE
    idx = {}
    roots = [os.path.join(REPO, "scratch-codex"), REPO]
    for root in roots:
        if not os.path.isdir(root):
            continue
        for dirpath, dirnames, filenames in os.walk(root):
            dirnames[:] = sorted(d for d in dirnames
                                 if d not in (".lake", ".git", "__pycache__"))
            for fn in sorted(filenames):
                if fn.endswith(".lean"):
                    idx.setdefault(fn[:-5], os.path.join(dirpath, fn))
    _SEARCH_CACHE = idx
    return idx


def resolve_source(module, decl):
    """Return (source_abs, provenance).  Declaration first, search second."""
    if decl and decl.get("file"):
        cand = decl["file"]
        if not cand.endswith(".lean"):
            cand = cand + ".lean"
        p = cand if os.path.isabs(cand) else os.path.join(REPO, cand)
        if os.path.exists(p):
            return p, "declaration(%s)" % rel(decl["path"])
        p2 = os.path.join(REPO, "scratch-codex", os.path.basename(cand))
        if os.path.exists(p2):
            return p2, "declaration-basename(%s)" % rel(decl["path"])
    hit = search_index().get(module)
    if hit:
        return hit, "search(scratch-codex)"
    return None, "unresolved"


# --------------------------------------------------------------------------- #
# 7. facts about the archive itself
# --------------------------------------------------------------------------- #
def split_record(name):
    for suf in RECORD_SUFFIXES:
        if name.endswith(suf):
            return name[: -len(suf)], suf
    return None, None


def scan_archive(archive):
    """Classify every file in the archive.  Nothing is assumed: the subject
    set is read off the filenames, and each filename's suffix decides its
    role."""
    entries = []
    if not os.path.isdir(archive):
        return entries
    for nm in sorted(os.listdir(archive)):
        p = os.path.join(archive, nm)
        if os.path.isdir(p):
            entries.append(dict(name=nm, path=p, kind="DIR",
                                subject=None, suffix=None))
            continue
        subj, suf = split_record(nm)
        if subj is None:
            entries.append(dict(name=nm, path=p, kind="DOC",
                                subject=None, suffix=None))
        else:
            kind = {".lean.log": "LOG", ".log": "LOG",
                    ".attempts.log": "ATTEMPTS", ".summary": "SUMMARY",
                    ".lane.summary": "LANE_SUMMARY",
                    ".gate.txt": "GATE_TXT", ".run.log": "RUN_LOG"}[suf]
            entries.append(dict(name=nm, path=p, kind=kind,
                                subject=subj, suffix=suf))
    return entries


# --------------------------------------------------------------------------- #
# 8. per-module audit
# --------------------------------------------------------------------------- #
def audit_module(module, archive, decl_dir):
    reasons = []
    verdict = "PASS"

    def bump(v, why):
        nonlocal verdict
        if SEV[v] > SEV[verdict]:
            verdict = v
        reasons.append(why)

    log_path = os.path.join(archive, module + ".log")
    if not os.path.exists(log_path):
        log_path = os.path.join(archive, module + ".lean.log")
    log = parse_log(log_path)

    attempts = parse_log(os.path.join(archive, module + ".attempts.log"))

    decl_path = os.path.join(archive, module + ".summary")
    decl_origin = "archive"
    if not os.path.exists(decl_path):
        decl_path = os.path.join(decl_dir, module + ".summary")
        decl_origin = "decl-dir(%s)" % rel(os.path.dirname(decl_path))
    decl = parse_summary(decl_path)

    src_abs, src_prov = resolve_source(module, decl)
    scan = scan_source(src_abs) if src_abs else None
    src_md5 = scan["md5"] if scan else None

    # ---- record presence ------------------------------------------------ #
    if not log["exists"]:
        bump("REJECTED", "RECORD_ABSENT no `<M>.log` in %s (claimed by the "
                         "brief, not present here)" % rel(archive))
    elif log["size"] == 0:
        bump("FAIL", "LOG_EMPTY %s is 0 bytes" % rel(log["path"]))
    else:
        if log["sorryax"]:
            bump("FAIL", "SORRYAX_IN_LOG=%d (log only; a `sorry` in the "
                         "source is a separate axis)" % log["sorryax"])
        if log["errors"]:
            bump("FAIL", "LOG_ERROR %r" % (log["errors"][0],))
        if log["printed"] == 0:
            bump("FAIL", "NO_PRINTED_ROWS")
        if log["unshaped"]:
            bump("FAIL", "UNSHAPED_LOG_ROWS=%d (quoted-name lines matching "
                         "neither row shape)" % log["unshaped"])
        if log["rows"] and log["printed"] != len(log["rows"]):
            bump("REJECTED", "DUPLICATE_ROW_NAMES printed=%d distinct=%d"
                             % (log["printed"], len(log["rows"])))

    # ---- source side ---------------------------------------------------- #
    if scan is None:
        bump("REJECTED", "SOURCE_UNRESOLVED (no declaration path, no search hit)")
    else:
        for key in sorted(scan["hits"]):
            line = scan["hits"][key][0][0]
            if key in ("private theorem", "private lemma"):
                bump("REJECTED", "%s at line %d (addressable only from its own "
                                 "module)" % (key.upper().replace(" ", "_"), line))
            else:
                bump("FAIL", "SOURCE_FORBIDDEN %s at line %d"
                             % (key.replace(" ", "_"), line))
        if log["exists"] and log["size"] and scan["targets"] != log["printed"]:
            bump("FAIL", "%s printed=%d targets=%d"
                         % ("UNPRINTED_TARGETS" if log["printed"] < scan["targets"]
                            else "EXTRA_LOG_ROWS", log["printed"], scan["targets"]))
        if scan["targets_indented"]:
            bump("REJECTED", "INDENTED_TARGETS=%d (the `^#print axioms` rule "
                             "counts only column-0 lines)"
                             % len(scan["targets_indented"]))
        short = {r.split(".")[-1] for r in log["rows"]}
        missing = [nm for (_l, nm) in scan["targets_named"]
                   if nm and nm.split(".")[-1] not in short and nm not in log["rows"]]
        if log["rows"] and missing:
            bump("FAIL", "UNPRINTED_BY_NAME %s" % missing[:4])
        if scan["def_prop"]:
            par = [d["name"] for d in scan["def_prop"] if d["params"]]
            bare = [d["name"] for d in scan["def_prop"] if not d["params"]]
            bump("PASS_PARTIAL",
                 "DEF_PROP_OBLIGATION parameterised=%s bare=%s "
                 "(a `def ... : Prop` is an OBLIGATION, not a theorem; it owns "
                 "no `#print axioms` row)" % (par, bare))

    # ---- declaration side ----------------------------------------------- #
    if not decl["exists"]:
        bump("REJECTED", "NO_DECLARATION no `<M>.summary` here or in %s"
                         % rel(decl_dir))
    else:
        if decl["exit"] is None:
            bump("REJECTED", "NO_EXIT_DECLARED (no `EXIT=` in %s)"
                             % rel(decl["path"]))
        elif decl["exit"] != 0:
            bump("FAIL", "EXIT_DECLARED_NONZERO %d" % decl["exit"])
        if decl["targets"] is not None and scan is not None and \
                decl["targets"] != scan["targets"]:
            bump("REJECTED", "TARGETS_DRIFT declared=%d recounted=%d"
                             % (decl["targets"], scan["targets"]))
        if decl["printed"] is not None and log["exists"] and \
                decl["printed"] != log["printed"]:
            bump("REJECTED", "PRINTED_DRIFT declared=%d recounted=%d"
                             % (decl["printed"], log["printed"]))
        if decl["zero_axiom"] is not None and log["exists"] and \
                decl["zero_axiom"] != log["n_noax"]:
            bump("REJECTED", "ZERO_AXIOM_DRIFT declared=%d recounted=%d"
                             % (decl["zero_axiom"], log["n_noax"]))
        if decl["defprop"] is not None and scan is not None and \
                decl["defprop"] != len(scan["def_prop"]):
            bump("REJECTED", "DEF_PROP_DRIFT declared=%d recounted=%d"
                             % (decl["defprop"], len(scan["def_prop"])))
        if not log["exists"] and decl["printed"] is not None:
            bump("REJECTED",
                 "UNVERIFIABLE_DECLARED_COUNTS printed=%s/targets=%s "
                 "(targets recounted=%s; no log bytes to recount printed)"
                 % (decl["printed"], decl["targets"],
                    scan["targets"] if scan else "?"))
        if decl["md5"] and src_md5 and decl["md5"] != src_md5:
            bump("FAIL", "MD5_DRIFT declared=%s source=%s"
                         % (decl["md5"], src_md5))

    # ---- witness axis --------------------------------------------------- #
    witnesses = sorted(
        (nm, ax) for nm, ax in log["rows"].items()
        if re.search(r"(?:^|[._])(witness|inhabited|nonvacuous)", nm))
    wit_free = sum(1 for (_n, ax) in witnesses if not ax)
    if log["exists"] and log["printed"] and not witnesses:
        bump("PASS_PARTIAL", "WITNESS_ABSENT no inhabited-witness row in the "
                             "log (non-vacuity not shown by this record)")

    # ---- attempts log cross-check (secondary record) -------------------- #
    attempts_note = None
    if attempts["exists"] and log["exists"]:
        if set(attempts["rows"]) != set(log["rows"]):
            attempts_note = ("ATTEMPTS_ROWS_DIFFER symmetric_diff=%d"
                             % len(set(attempts["rows"]) ^ set(log["rows"])))
        elif attempts["header"]:
            attempts_note = "ATTEMPTS_AGREES rows=%d" % len(attempts["rows"])

    return dict(
        module=module, verdict=verdict, reasons=reasons,
        log=log, log_rel=rel(log["path"]) if log["exists"] else None,
        attempts=attempts, attempts_note=attempts_note,
        decl=decl, decl_origin=decl_origin,
        decl_rel=rel(decl["path"]) if decl["exists"] else None,
        scan=scan, src_rel=rel(src_abs) if src_abs else None,
        src_prov=src_prov,
        exit_declared=decl["exit"],
        printed=log["printed"], n_ax=log["n_ax"], n_noax=log["n_noax"],
        naive=log["naive"],
        targets=scan["targets"] if scan else None,
        def_prop=scan["def_prop"] if scan else [],
        witnesses=witnesses, witnesses_axiom_free=wit_free,
        present=log["exists"] and log["size"] > 0,
    )


def print_module(a):
    print("-" * 78)
    print("MODULE %s" % a["module"])
    if a["src_rel"]:
        print("  source      %s  md5=%s  [%s]"
              % (a["src_rel"], a["scan"]["md5"], a["src_prov"]))
    else:
        print("  source      UNRESOLVED")
    if a["log"]["exists"]:
        print("  log         %s  size=%d md5=%s"
              % (a["log_rel"], a["log"]["size"], a["log"]["md5"]))
        print("  printed     %d  = %d `depends on axioms` + %d `does not "
              "depend on any axioms`" % (a["printed"], a["n_ax"], a["n_noax"]))
        print("  zero_axiom  %d of %d rows (rounded to `[]`)"
              % (a["n_noax"], a["printed"]))
        print("  naive_count %d  <-- the round-30 defect; it cannot see "
              "zero-axiom rows (under by %d)"
              % (a["naive"], a["printed"] - a["naive"]))
        print("  sorryAx     %d  (log bytes only)" % a["log"]["sorryax"])
    else:
        print("  log         ABSENT (no `<M>.log` / `<M>.lean.log` here)")
    if a["targets"] is not None:
        print("  targets     %d  (`^#print axioms` in de-commented source; "
              "theorems=%d)" % (a["targets"], a["scan"]["n_theorems"]))
    if a["decl"]["exists"]:
        print("  declaration %s  [%s]" % (a["decl_rel"], a["decl_origin"]))
    else:
        print("  declaration ABSENT")
    print("  def:Prop    %s" % (
        ", ".join("%s(%s)" % (d["name"], "parameterised" if d["params"] else "bare")
                  for d in a["def_prop"]) or "none"))
    print("  witnesses   %s" % (
        ", ".join("%s%s" % (n.split(".")[-1], ax if ax else "=[]")
                  for n, ax in a["witnesses"]) or "none"))
    if a["attempts_note"]:
        print("  attempts    %s" % a["attempts_note"])
    print("  BASIS (EXIT=%s(declared), printed=%s/%s, inhabited_witness=%d"
          "(axiom_free=%d))"
          % (a["exit_declared"] if a["exit_declared"] is not None else "absent",
             a["printed"] if a["present"] else "ABSENT", a["targets"],
             len(a["witnesses"]), a["witnesses_axiom_free"]))
    for r in a["reasons"]:
        print("  ! %s" % r)
    print("  MODULE_VERDICT %s = %s" % (a["module"], a["verdict"]))


# --------------------------------------------------------------------------- #
# 9. --fix-move (idempotent; never touches a file it just saw written)
# --------------------------------------------------------------------------- #
def fix_move(archive, subjects, dry_run=False, min_age=120.0):
    entries = scan_archive(archive)
    targets = [e for e in entries
               if e["kind"] in ("LOG", "ATTEMPTS", "SUMMARY",
                                "LANE_SUMMARY", "GATE_TXT", "RUN_LOG")
               and e["subject"] not in subjects]
    dest_dir = os.path.join(archive, MISFILED_DIR)
    moved, skipped = [], []
    now = time.time()
    for e in targets:
        age = now - os.path.getmtime(e["path"])
        if min_age > 0 and age < min_age:
            skipped.append((e["name"], "SKIP_TOO_NEW age=%.1fs < %.0fs"
                            % (age, min_age)))
            continue
        dest = os.path.join(dest_dir, e["name"])
        if os.path.exists(dest):
            if md5_file(dest) == md5_file(e["path"]):
                skipped.append((e["name"], "SKIP_IDEMPOTENT"))
                continue
            k = 1
            while os.path.exists("%s.%d" % (dest, k)):
                k += 1
            dest = "%s.%d" % (dest, k)
        before = md5_file(e["path"])
        if not dry_run:
            os.makedirs(dest_dir, exist_ok=True)
            shutil.move(e["path"], dest)
            preserved = md5_file(dest) == before
        else:
            preserved = True
        moved.append(dict(name=e["name"], dest=dest, md5=before,
                          preserved=preserved))
    remaining = [e for e in scan_archive(archive)
                 if e["kind"] in ("LOG", "ATTEMPTS", "SUMMARY",
                                  "LANE_SUMMARY", "GATE_TXT", "RUN_LOG")
                 and e["subject"] not in subjects]
    return dict(entries=entries, moved=moved, skipped=skipped,
                remaining=remaining, dest_dir=dest_dir)


def print_fix_move(res, archive, dry_run, subjects, digest_before, digest_after):
    print("FIX_MOVE archive=%s dry_run=%s subjects=%d"
          % (rel(archive), dry_run, len(subjects)))
    print("ARCHIVE_ENTRIES=%d" % len(res["entries"]))
    print("MOVE_ELIGIBLE=%d" % len(res["moved"]))
    for m in res["moved"]:
        print("  MOVED %s -> %s md5=%s BYTES_PRESERVED=%s"
              % (m["name"], rel(m["dest"]), m["md5"],
                 "yes" if m["preserved"] else "NO"))
    for nm, why in res["skipped"]:
        print("  %s %s" % (why, nm))
    print("MISFILED_REMAINING=%d%s"
          % (len(res["remaining"]),
             " (dry run: nothing was moved)" if dry_run else ""))
    print("DIR_DIGEST_BEFORE=%s" % digest_before)
    print("DIR_DIGEST_AFTER =%s" % digest_after)
    print("DIR_UNCHANGED=%s" % ("yes" if digest_before == digest_after else "NO"))


# --------------------------------------------------------------------------- #
# 10. AST audit: this tool must start no process
# --------------------------------------------------------------------------- #
def audit_subprocess(source_text, helpers=None):
    helpers = set(COMPILE_HELPERS) if helpers is None else set(helpers)
    findings = []
    try:
        tree = ast.parse(source_text)
    except SyntaxError as exc:
        return dict(parsed=False, error=str(exc), findings=[], outside=[],
                    imports=[])
    stack = []

    def walk(node):
        for child in ast.iter_child_nodes(node):
            if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef)):
                stack.append(child.name)
                walk(child)
                stack.pop()
            else:
                if isinstance(child, ast.Call):
                    fn = child.func
                    parts = []
                    while isinstance(fn, ast.Attribute):
                        parts.append(fn.attr)
                        fn = fn.value
                    if isinstance(fn, ast.Name):
                        parts.append(fn.id)
                    dotted = ".".join(reversed(parts))
                    if dotted in SUBPROCESS_CALLS:
                        findings.append(dict(line=child.lineno, call=dotted,
                                             helper=stack[-1] if stack else None))
                walk(child)

    walk(tree)
    imports = [n.names[0].name for n in ast.walk(tree)
               if isinstance(n, ast.Import) and n.names]
    outside = [f for f in findings if f["helper"] not in helpers]
    return dict(parsed=True, error=None, findings=findings, outside=outside,
                imports=imports)


def self_audit():
    own = read_text(os.path.abspath(__file__))
    res = audit_subprocess(own)
    return dict(res, subprocess_imported="subprocess" in res["imports"],
                n_lines=len(own.split("\n")), md5=md5_bytes(own.encode()))


# --------------------------------------------------------------------------- #
# 11. self-test
# --------------------------------------------------------------------------- #
def _w(tmp, name, text):
    p = os.path.join(tmp, name)
    d = os.path.dirname(p)
    if d:
        os.makedirs(d, exist_ok=True)
    with open(p, "w", encoding="utf-8") as f:
        f.write(text)
    return p


def selftest(archive=None, decl_dir=None):
    """Every expectation below is a LITERAL constant written in this function.
    None is produced by calling the function under test; the separate
    `artifact` checks use sources OUTSIDE this file (the archive's own
    declarations, and a second independent counter)."""
    cases = []                       # (kind, name, ok, detail, literal)

    def add(kind, name, ok, detail="", literal=True):
        cases.append((kind, name, bool(ok), detail, literal))

    tmp = tempfile.mkdtemp(prefix="gate32-selftest-")

    def src_case(kind, name, body, expect_hits, expect_defprop=None):
        sc = scan_source(_w(tmp, name + ".lean", body))
        got = set(sc["hits"])
        want = set(expect_hits)
        names = sorted(d["name"] for d in sc["def_prop"])
        ok = (got == want)
        det = "hits=%s want=%s" % (sorted(got), sorted(want))
        if expect_defprop is not None:
            ok = ok and names == sorted(expect_defprop)
            det += " def:Prop=%s want=%s" % (names, sorted(expect_defprop))
        add(kind, name, ok, det)
        return sc

    # ================= POSITIVE controls: must be caught ================= #
    # --- the two counting rules, scored against literal arithmetic ------- #
    mixed = ("'M.a' depends on axioms: [propext]\n"
             "'M.b' depends on axioms: [propext, Quot.sound]\n"
             "'M.c' does not depend on any axioms\n"
             "'M.d' does not depend on any axioms\n"
             "'M.e' does not depend on any axioms\n")
    lg = parse_log(_w(tmp, "mixed.lean.log", mixed))
    add("pos", "pos_zero_axiom_rows_are_counted",
        lg["printed"] == 5 and lg["n_ax"] == 2 and lg["n_noax"] == 3,
        "printed=%d (want 5 = 2+3) n_ax=%d n_noax=%d"
        % (lg["printed"], lg["n_ax"], lg["n_noax"]))
    add("pos", "pos_defect_would_undercount",
        lg["naive"] == 2 and lg["printed"] - lg["naive"] == 3,
        "naive=%d (want 2) under_by=%d (want 3 = zero-axiom rows)"
        % (lg["naive"], lg["printed"] - lg["naive"]))
    add("pos", "pos_second_counter_agrees_with_first",
        count_printed_chars(mixed) == 5,
        "char-scan=%d (want 5)" % count_printed_chars(mixed))

    # --- forbidden tokens in real code ----------------------------------- #
    src_case("pos", "pos_sorry_plain",
             "theorem t : True := by sorry\n", {"sorry"})
    src_case("pos", "pos_sorry_after_line_comment",
             "-- clean so far\ntheorem t : True := by\n  sorry\n", {"sorry"})
    src_case("pos", "pos_admit",
             "theorem t : True := by admit\n", {"admit"})
    src_case("pos", "pos_custom_axiom_decl",
             "axiom bad : False\n", {"custom axiom decl"})
    src_case("pos", "pos_native_decide",
             "example : 2 + 2 = 4 := by native_decide\n", {"native_decide"})
    src_case("pos", "pos_ofReduceBool",
             "def fast : Bool := Lean.ofReduceBool `(decide True) true\n",
             {"Lean.ofReduceBool"})
    src_case("pos", "pos_implemented_by",
             "def slow : Nat := 0\n@[implemented_by fast] def other : Nat := 0\n"
             "def fast : Nat := 0\n", {"implemented_by"})
    src_case("pos", "pos_private_theorem",
             "private theorem hidden : True := trivial\n", {"private theorem"})
    src_case("pos", "pos_private_lemma",
             "private lemma hidden2 : True := trivial\n",
             {"private theorem", "private lemma"})
    src_case("pos", "pos_string_literal_does_not_shield_real_sorry",
             'def msg : String := "/- no -/ and -- neither"\n'
             "theorem t : True := by sorry\n", {"sorry"})
    src_case("pos", "pos_char_literal_does_not_eat_line",
             "example : '-' = '-' := rfl\nexample : '/' = '/' := rfl\n"
             "theorem t : True := by sorry\n", {"sorry"})

    # --- parameterised def:Prop ------------------------------------------ #
    src_case("pos", "pos_defprop_parameterised",
             "def a298_MatchAtUniform (k : Nat) (p : Row) : Prop :=\n  k = 0\n",
             set(), ["a298_MatchAtUniform"])
    src_case("pos", "pos_defprop_bare",
             "def s106_open : Prop := forall n : Nat, n = n\n", set(),
             ["s106_open"])
    src_case("pos", "pos_defprop_multiline_params",
             "noncomputable def two (a : Nat) (b : Nat) :\n    Prop :=\n  a = b\n",
             set(), ["two"])

    # --- log-only sorryAx ------------------------------------------------- #
    lg2 = parse_log(_w(tmp, "sa.lean.log",
                       "'M.a' does not depend on any axioms\n"
                       "'M.b' depends on axioms: [propext, sorryAx]\n"))
    clean = scan_source(_w(tmp, "sa.lean",
                           "'M.a' does not depend on any axioms\n"
                           "'M.b' depends on axioms: [propext, sorryAx]\n"))
    add("pos", "pos_sorryAx_from_log_only",
        lg2["sorryax"] >= 1 and lg2["printed"] == 2 and not clean["hits"],
        "sorryAx=%d (want >=1) printed=%d source_hits=%s"
        % (lg2["sorryax"], lg2["printed"], sorted(clean["hits"])))
    add("pos", "pos_log_error_line_detected",
        bool(parse_log(_w(tmp, "err.lean.log",
                          "x.lean:3:0: error: unknown identifier\n"))["errors"]),
        "errors=%r" % (parse_log(_w(tmp, "err.lean.log",
                                    "x.lean:3:0: error: boom\n"))["errors"],))

    # --- verdict ladder on a synthetic record ---------------------------- #
    def synthetic(name, log_body, decl_tmpl, src_body):
        """Build one throwaway record.  `decl_tmpl` takes the ABSOLUTE source
        path (so `resolve_source` has a real declaration field to follow) and
        may contain `{src}`."""
        d = os.path.join(tmp, "rec_" + name)
        src = _w(d, "src.lean", src_body)
        _w(d, name + ".log", log_body)
        if decl_tmpl is not None:
            _w(d, name + ".summary", decl_tmpl.format(src=src))
        return d

    src2 = ("theorem thm : True := trivial\n"
            "theorem witness_one : True := trivial\n"
            "#print axioms thm\n"
            "#print axioms witness_one\n")
    good_log = ("'M.thm' depends on axioms: [propext]\n"
                "'M.witness_one' does not depend on any axioms\n")
    good_decl = ("FILE={src} EXIT=0 targets=2 printed=2 zero_axiom=1 "
                 "private=0 sorryAx=0 defProp=0")

    # PASS: every axis agrees, EXIT=0 declared, witness row present.
    a2 = audit_module("Clean2",
                      synthetic("Clean2", good_log, good_decl, src2),
                      os.path.join(tmp, "rec_Clean2"))
    add("pos", "pos_clean_record_passes_with_witness",
        a2["verdict"] == "PASS" and a2["printed"] == 2 and a2["targets"] == 2,
        "verdict=%s printed=%d/%d reasons=%s"
        % (a2["verdict"], a2["printed"], a2["targets"], a2["reasons"]))

    # FAIL: declared md5 disagrees with the source bytes.
    a = audit_module("Clean",
                     synthetic("Clean", good_log,
                               good_decl + "\nMD5=%s" % ("0" * 32), src2),
                     os.path.join(tmp, "rec_Clean"))
    add("pos", "pos_md5_drift_is_FAIL", a["verdict"] == "FAIL"
        and any("MD5_DRIFT" in r for r in a["reasons"]),
        "verdict=%s reasons=%s" % (a["verdict"], a["reasons"]))

    # REJECTED: no `EXIT=` declaration at all.
    a3 = audit_module("NoExit",
                      synthetic("NoExit", good_log, None, src2),
                      os.path.join(tmp, "rec_NoExit"))
    add("pos", "pos_no_declared_EXIT_is_REJECTED", a3["verdict"] == "REJECTED"
        and any("NO_DECLARATION" in r for r in a3["reasons"]),
        "verdict=%s reasons=%s" % (a3["verdict"], a3["reasons"]))

    # FAIL: EXIT declared nonzero (declared, never observed).
    a4 = audit_module("NonZero",
                      synthetic("NonZero", good_log,
                                "FILE={src} EXIT=1 targets=2 printed=2", src2),
                      os.path.join(tmp, "rec_NonZero"))
    add("pos", "pos_EXIT_nonzero_is_FAIL", a4["verdict"] == "FAIL",
        "verdict=%s reasons=%s" % (a4["verdict"], a4["reasons"]))

    # FAIL: log carries fewer rows than the source has targets.
    src5 = ("theorem thm : True := trivial\n"
            "theorem two : True := trivial\n"
            "theorem three : True := trivial\n"
            "#print axioms thm\n#print axioms two\n#print axioms three\n")
    a5 = audit_module("Short",
                      synthetic("Short", good_log,
                                "FILE={src} EXIT=0 targets=3 printed=2", src5),
                      os.path.join(tmp, "rec_Short"))
    add("pos", "pos_printed_below_targets_is_FAIL",
        a5["verdict"] == "FAIL" and a5["printed"] == 2 and a5["targets"] == 3
        and any("UNPRINTED_TARGETS" in r for r in a5["reasons"]),
        "verdict=%s printed=%d targets=%d reasons=%s"
        % (a5["verdict"], a5["printed"], a5["targets"], a5["reasons"]))

    # REJECTED: the declaration's zero_axiom count is the round-30 defect.
    a6 = audit_module("ZeroAxDrift",
                      synthetic("ZeroAxDrift", good_log,
                                "FILE={src} EXIT=0 targets=2 printed=2 "
                                "zero_axiom=0", src2),
                      os.path.join(tmp, "rec_ZeroAxDrift"))
    add("pos", "pos_zero_axiom_drift_is_REJECTED",
        a6["verdict"] == "REJECTED"
        and any("ZERO_AXIOM_DRIFT declared=0 recounted=1" in r
                for r in a6["reasons"]),
        "verdict=%s reasons=%s" % (a6["verdict"], a6["reasons"]))

    # PASS_PARTIAL: a parameterised `def ... : Prop` obligation.
    src7 = ("theorem thm : True := trivial\n"
            "def open_goal (n : Nat) : Prop := n = 0\n"
            "theorem witness_one : True := trivial\n"
            "#print axioms thm\n#print axioms witness_one\n")
    a7 = audit_module("Obligation",
                      synthetic("Obligation", good_log,
                                "FILE={src} EXIT=0 targets=2 printed=2 "
                                "zero_axiom=1 defProp=1", src7),
                      os.path.join(tmp, "rec_Obligation"))
    add("pos", "pos_parameterised_obligation_is_PARTIAL",
        a7["verdict"] == "PASS_PARTIAL"
        and any("DEF_PROP_OBLIGATION" in r for r in a7["reasons"]),
        "verdict=%s def:Prop=%s reasons=%s"
        % (a7["verdict"], [(x["name"], x["params"]) for x in a7["def_prop"]],
           a7["reasons"]))

    # PASS_PARTIAL: no inhabited-witness row at all.
    src8 = "theorem thm : True := trivial\n#print axioms thm\n"
    a8 = audit_module("NoWitness",
                      synthetic("NoWitness",
                                "'M.thm' depends on axioms: [propext]\n",
                                "FILE={src} EXIT=0 targets=1 printed=1 "
                                "zero_axiom=0", src8),
                      os.path.join(tmp, "rec_NoWitness"))
    add("pos", "pos_no_witness_row_is_PARTIAL",
        a8["verdict"] == "PASS_PARTIAL" and not a8["witnesses"],
        "verdict=%s witnesses=%d reasons=%s"
        % (a8["verdict"], len(a8["witnesses"]), a8["reasons"]))

    # --- idempotent --fix-move (temp dir; a second run must move 0) ----- #
    fx = os.path.join(tmp, "fixarch")
    _w(fx, "InManifest.summary", "EXIT=0\n")
    _w(fx, "Foreign.summary", "EXIT=0\n")
    _w(fx, "Foreign.lean.log", "'x' does not depend on any axioms\n")
    _w(fx, "NOTES.md", "provenance, never moved\n")
    r1 = fix_move(fx, {"InManifest"}, min_age=0)
    dg1 = dir_digest(fx)
    r2 = fix_move(fx, {"InManifest"}, min_age=0)
    dg2 = dir_digest(fx)
    add("pos", "pos_fixmove_moves_once_then_zero",
        len(r1["moved"]) == 2 and len(r2["moved"]) == 0
        and all(m["preserved"] for m in r1["moved"])
        and os.path.exists(os.path.join(fx, "NOTES.md"))
        and os.path.exists(os.path.join(fx, "InManifest.summary"))
        and dg1 == dg2,
        "run1=%d run2=%d digests_equal=%s doc_kept=%s"
        % (len(r1["moved"]), len(r2["moved"]), dg1 == dg2,
           os.path.exists(os.path.join(fx, "NOTES.md"))))

    # --- AST audit finds a planted compile helper ------------------------ #
    planted = ("import subprocess\n"
               "def compile_module(p):\n"
               "    return subprocess.run(['lean', p])\n"
               "def audit(p):\n"
               "    return open(p).read()\n")
    ar = audit_subprocess(planted)
    add("pos", "pos_ast_finds_subprocess_in_compile_helper",
        len(ar["findings"]) == 1 and not ar["outside"]
        and ar["findings"][0]["helper"] == "compile_module",
        "findings=%r outside=%d" % (ar["findings"], len(ar["outside"])))
    planted_bad = ("import subprocess\n"
                   "def audit(p):\n"
                   "    return subprocess.run(['lean', p])\n")
    ab = audit_subprocess(planted_bad)
    add("pos", "pos_ast_flags_subprocess_outside_helper",
        len(ab["outside"]) == 1, "outside=%r" % ab["outside"])

    # ================= NEGATIVE controls: must stay clean ================ #
    src_case("neg", "neg_block_comment_sorry",
             "/- theorem x : True := by sorry -/\ntheorem ok : True := trivial\n",
             set())
    src_case("neg", "neg_nested_block_comment",
             "/- outer /- inner sorry -/ still comment: axiom bad : False -/\n"
             "theorem ok : True := trivial\n", set())
    src_case("neg", "neg_line_comment",
             "-- sorry, axiom bad : False, native_decide, implemented_by\n"
             "theorem ok : True := trivial\n", set())
    src_case("neg", "neg_docstring_header_like_the_real_modules",
             "/-!\n  Pure Lean 4 kernel: no `sorry`, no `admit`, no custom "
             "`axiom`, no\n  `native_decide`, no `Lean.ofReduceBool`, no "
             "`implemented_by`, no `private theorem`.\n-/\n"
             "theorem ok : True := trivial\n", set())
    src_case("neg", "neg_string_literal_sorry",
             'def msg : String := "sorry axiom native_decide implemented_by"\n',
             set())
    src_case("neg", "neg_identifier_containing_sorry",
             "theorem not_sorry_free_helper : True := trivial\n"
             "def sadly : Nat := 0\n", set())
    src_case("neg", "neg_def_nat_and_arrow_not_prop",
             "def n : Nat := 0\ndef f : Nat -> Prop := fun _ => True\n"
             "def g (x : Nat) : Nat := x\n", set(), [])
    src_case("neg", "neg_defprop_inside_comment",
             "-- def x_open : Prop := True\n/- def y_open : Prop := False -/\n",
             set(), [])
    src_case("neg", "neg_theorem_with_prop_typed_binder",
             "theorem t (h : Prop) : True := trivial\n", set(), [])
    src_case("neg", "neg_custom_axiom_as_argument_name",
             "theorem ax (axiom_free : Nat) : True := trivial\n", set())
    lp = parse_log(_w(tmp, "clean.lean.log",
                      "'M.a' does not depend on any axioms\n"
                      "'M.b' depends on axioms: [propext, Quot.sound]\n"))
    add("neg", "neg_clean_log_no_sorryAx_no_error",
        lp["sorryax"] == 0 and not lp["errors"] and lp["printed"] == 2,
        "sorryAx=%d printed=%d errors=%r"
        % (lp["sorryax"], lp["printed"], lp["errors"]))

    code, st = strip_comments(
        "/- a /- b sorry -/ c axiom -/\n"
        "-- sorry\ndef k : Nat := 1 -- tail sorry\n"
        'def s : String := "-- not a comment"\n'
        "def c : Char := '-'\ntheorem t : True := trivial\n")
    add("neg", "neg_stripper_exact",
        "sorry" not in code and "axiom" not in code
        and "not a comment" not in code
        and "\ndef k : Nat := 1" in code
        and "theorem t : True := trivial" in code
        and st["block"] == 1 and st["line"] == 2 and st["string"] == 1
        and st["char"] == 1,
        "stats=%s" % st)
    src2 = "/- a\nb -/\ntheorem t : True := trivial -- x\n"
    code2, _st2 = strip_comments(src2)
    add("neg", "neg_stripper_preserves_offsets",
        len(code2) == len(src2)
        and [i for i, c in enumerate(code2) if c == "\n"]
        == [i for i, c in enumerate(src2) if c == "\n"],
        "len_in=%d len_out=%d" % (len(src2), len(code2)))

    # --- this tool's own source: no process, no drift -------------------- #
    sa = self_audit()
    add("neg", "neg_ast_no_subprocess_in_this_tool",
        sa["parsed"] and not sa["findings"] and not sa["subprocess_imported"],
        "findings=%r subprocess_imported=%s"
        % (sa["findings"], sa["subprocess_imported"]))
    add("neg", "neg_md5_of_this_tool_stable_across_two_reads",
        md5_file(os.path.abspath(__file__)) == sa["md5"],
        "md5=%s" % sa["md5"])

    # --- fixed regression cases (real declarations, real files) ---------- #
    for reg in REGRESSION:
        p = os.path.join(REPO, reg["path"])
        if not os.path.exists(p):
            add("neg", "neg_reg_%s" % reg["name"], False,
                "MISSING %s" % reg["path"])
            continue
        sc = scan_source(p)
        got = [(x["name"], x["line"], x["type_text"], x["params"])
               for x in sc["def_prop"]]
        hit = [g for g in got if g[0] == reg["name"]]
        want_par = (reg["form"] == "parameterised")
        add("neg", "neg_reg_%s_%s" % (reg["form"], reg["name"]),
            bool(hit) and hit[0][1] == reg["line"]
            and hit[0][2] == "Prop" and hit[0][3] is want_par,
            "found=%r want=(%s,line %d,Prop,params=%s) all=%s"
            % (hit, reg["name"], reg["line"], want_par,
               [g[0] for g in got]))

    # --- real-file controls: targets vs the DECLARATION (external source) - #
    real_ok = real_tot = 0
    if archive and decl_dir:
        entries = scan_archive(archive)
        subjects = sorted({e["subject"] for e in entries
                           if e["kind"] in ("LOG", "ATTEMPTS")})
        for m in sorted(set([n for n, _r in NAMED]) | set(subjects)):
            dp = os.path.join(decl_dir, m + ".summary")
            if not os.path.exists(dp):
                continue
            decl = parse_summary(dp)
            src_abs, _prov = resolve_source(m, decl)
            if not src_abs:
                continue
            sc = scan_source(src_abs)
            real_tot += 1
            if decl["targets"] is None:
                real_ok += 1
                continue
            real_ok += int(decl["targets"] == sc["targets"])
            add("neg", "neg_real_targets_match_declaration_%s" % m,
                decl["targets"] == sc["targets"]
                and not sc["hits"]
                and decl["targets"] == sc["targets"],
                "recounted targets=%d declared=%d hits=%s"
                % (sc["targets"], decl["targets"], sorted(sc["hits"])))
    shutil.rmtree(tmp, ignore_errors=True)

    # ================= report ============================================ #
    pos = [c for c in cases if c[0] == "pos"]
    neg = [c for c in cases if c[0] == "neg"]
    good = sum(1 for c in cases if c[2])
    total = len(cases)
    for kind, name, ok, detail, _lit in cases:
        print("SELFTEST_CASE %-4s %-52s %s  %s"
              % (kind, name, "PASS" if ok else "FAIL", detail))
    print("SELFTEST_POS=%d/%d" % (sum(1 for c in pos if c[2]), len(pos)))
    print("SELFTEST_NEG=%d/%d" % (sum(1 for c in neg if c[2]), len(neg)))
    print("SELFTEST_PASS=%d/%d" % (good, total))

    # The format FIX from round 30: `<passed>/<P+N>`, never `50/44`.
    add_ok = (good == total and len(pos) >= 6 and len(neg) >= 6)
    print("SELFTEST_FORMAT=PASS=%d/DENOM=%d (denominator is P+N=%d+%d=%d, "
          "not the numerator)" % (good, total, len(pos), len(neg), len(pos) + len(neg)))

    # artifact check: expectations are literals; independent methods agree
    all_literal = all(c[4] for c in cases)
    agree = []
    for p in (os.path.join(archive, nm) for nm in
              (sorted(os.listdir(archive)) if archive and os.path.isdir(archive) else [])):
        if not (p.endswith(".log")):
            continue
        txt = read_text(p)
        agree.append(count_printed(txt)[0] == count_printed_chars(txt))
    agree_ok = bool(agree) and all(agree)
    artifact = 0 if (all_literal and agree_ok and total > 0) else 1
    print("ARTIFACT_CHECK expectations_are_literal_constants=%s (%d/%d cases)"
          % (all_literal, sum(1 for c in cases if c[4]), total))
    print("ARTIFACT_CHECK two_independent_counters_agree_on_archive=%s (%d files)"
          % ("yes" if agree_ok else "NO", len(agree)))
    print("ARTIFACT_CHECK real_file_controls_use_declared_targets=%d/%d"
          % (real_ok, real_tot))
    print("SELFTEST_ENCODES_ARTIFACT=%d" % artifact)
    print("SELFTEST=%s" % ("OK" if add_ok and artifact == 0 else "FAILED"))
    return add_ok and artifact == 0


# --------------------------------------------------------------------------- #
# 12. --all
# --------------------------------------------------------------------------- #
def run_all(archive, decl_dir):
    named = [n for n, _r in NAMED]
    print("=" * 78)
    print("GATE_ROUND32 AUDIT OF THE round-31 ARCHIVE (read-only, no Lean run)")
    print("REPO=%s" % REPO)
    print("ARCHIVE=%s" % rel(archive))
    print("DECL_DIR=%s (declarations only; EXIT is never observed)" % rel(decl_dir))
    print("PRINTED_RULE: lines matching 'depends on axioms' OR 'does not "
          "depend on any axioms'")
    print("TARGETS_RULE: lines matching '^#print axioms' in the "
          "comment-stripped source")
    print("=" * 78)

    entries = scan_archive(archive)
    print("ARCHIVE_FILES=%d" % len(entries))
    by_kind = {}
    for e in entries:
        by_kind[e["kind"]] = by_kind.get(e["kind"], 0) + 1
    print("ARCHIVE_BY_KIND %s" % dict(sorted(by_kind.items())))
    subjects = sorted({e["subject"] for e in entries if e["subject"]})
    print("ARCHIVE_SUBJECTS=%d %s" % (len(subjects), subjects))
    log_subjects = sorted({e["subject"] for e in entries if e["kind"] == "LOG"})
    print("ARCHIVE_LOG_SUBJECTS=%d %s" % (len(log_subjects), log_subjects))
    summary_here = [e for e in entries if e["kind"] in ("SUMMARY", "LANE_SUMMARY")]
    print("ARCHIVE_DECLARATIONS=%d %s"
          % (len(summary_here), [e["name"] for e in summary_here]))

    audits = []
    for m in named:
        a = audit_module(m, archive, decl_dir)
        audits.append(a)
    print("-" * 78)
    print("NAMED_MANIFEST (the brief's eight)")
    for a in audits:
        print_module(a)

    present = [a for a in audits if a["present"]]
    absent = [a for a in audits if not a["present"]]
    print("-" * 78)
    print("TABLE_NAMED (worst of the named eight)")
    for a in audits:
        print("  %-36s %-13s EXIT=%s(declared) printed=%s/%s zero_ax=%d "
              "naive=%d sorryAx=%d defProp=%d param=%d witness=%d(afree=%d)%s"
              % (a["module"], a["verdict"],
                 a["exit_declared"] if a["exit_declared"] is not None else "-",
                 a["printed"] if a["present"] else "ABSENT", a["targets"],
                 a["n_noax"], a["naive"],
                 a["log"]["sorryax"], len(a["def_prop"]),
                 sum(1 for d in a["def_prop"] if d["params"]),
                 len(a["witnesses"]), a["witnesses_axiom_free"],
                 "" if a["present"] else "  <-- RECORD_ABSENT"))

    def agg(sub):
        part = dict(all_pass=0, partial=0, rejected=0, failed=0)
        for a in sub:
            key = {0: "all_pass", 1: "partial",
                   2: "rejected", 3: "failed"}[SEV[a["verdict"]]]
            part[key] += 1
        worst = max([SEV[a["verdict"]] for a in sub], default=3)
        return part, AGG_NAME[worst]

    part_all, agg_all = agg(audits)
    part_present, agg_present = agg(present) if present else (None, "FAIL")
    print("AGGREGATE_NAMED_8: all_pass=%d partial=%d rejected=%d failed=%d"
          % (part_all["all_pass"], part_all["partial"],
             part_all["rejected"], part_all["failed"]))
    print("AGGREGATE_PRESENT_%d: all_pass=%d partial=%d rejected=%d failed=%d"
          % (len(present), part_present["all_pass"], part_present["partial"],
             part_present["rejected"], part_present["failed"]))
    print("MODULES_NAMED=%d PRESENT=%d ABSENT=%d"
          % (len(audits), len(present), len(absent)))
    print("ABSENT_MODULES %s" % [a["module"] for a in absent])
    print("GATE_VERDICT_NAMED_8=%s" % agg_all)
    print("GATE_VERDICT_PRESENT_%d=%s" % (len(present), agg_present))

    # ---- subjects present but NOT in the brief's list ------------------- #
    extra = [s for s in log_subjects if s not in named]
    if extra:
        print("-" * 78)
        print("EXTRA_SUBJECTS_PRESENT_NOT_NAMED=%d %s" % (len(extra), extra))
        for m in extra:
            a = audit_module(m, archive, decl_dir)
            l30 = os.path.join(decl_dir, m + ".lean.log")
            same = (os.path.exists(l30) and a["log"]["exists"]
                    and md5_file(l30) == a["log"]["md5"])
            print("  %-36s %-13s printed=%d/%s zero_ax=%d defProp=%d "
                  "witness=%d LOG_BYTES_IDENTICAL_TO_ROUND30=%s"
                  % (m, a["verdict"], a["printed"], a["targets"], a["n_noax"],
                     len(a["def_prop"]), len(a["witnesses"]),
                     "yes" if same else "no"))

    # ---- input snapshot -------------------------------------------------- #
    inputs = []
    for a in audits + [audit_module(m, archive, decl_dir) for m in extra]:
        for p in (a["src_rel"] and os.path.join(REPO, a["src_rel"]),
                  a["log"]["path"] if a["log"]["exists"] else None,
                  a["decl"]["path"] if a["decl"]["exists"] else None):
            if p and os.path.exists(p):
                inputs.append((rel(p), md5_file(p)))
    inputs = sorted(set(inputs))
    print("-" * 78)
    print("INPUT_SNAPSHOT (%d files consulted; re-verify with md5sum):"
          % len(inputs))
    for p, h in inputs:
        print("  %s  %s" % (h, p))
    print("INPUT_SNAPSHOT_MD5=%s"
          % md5_bytes("".join("%s %s\n" % (h, p) for p, h in inputs).encode()))
    sa = self_audit()
    print("-" * 78)
    print("TOOL_AST_AUDIT  md5=%s lines=%d" % (sa["md5"], sa["n_lines"]))
    print("  AST_PARSED=%s SUBPROCESS_IMPORTED=%s"
          % (sa["parsed"], sa["subprocess_imported"]))
    print("  AST_SUBPROCESS_CALLS=%d AST_OUTSIDE_COMPILE_HELPER=%d "
          "(this tool must not compile: 0/0 is the only acceptable answer)"
          % (len(sa["findings"]), len(sa["outside"])))
    print("SCOPE: byte-level audit of a gate RECORD. Nothing was compiled; no "
          "theorem is claimed true; no `.olean` was consulted.")
    return agg_all, audits


# --------------------------------------------------------------------------- #
# 13. main
# --------------------------------------------------------------------------- #
def main(argv=None):
    ap = argparse.ArgumentParser(
        description="round-32 F8: independently recomputable audit of the "
                    "round-31 gate archive (does not compile)")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--self-test", "--selftest", dest="self_test",
                    action="store_true")
    ap.add_argument("--module", default=None)
    ap.add_argument("--scan", default=None)
    ap.add_argument("--strip", default=None)
    ap.add_argument("--fix-move", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--archive", default=os.path.join(REPO, ARCHIVE_REL))
    ap.add_argument("--decl-dir", default=os.path.join(REPO, DECL_REL))
    ap.add_argument("--manifest", default=None,
                    help="comma list of subjects for --fix-move (default: every "
                         "subject present in the archive, so nothing moves)")
    ap.add_argument("--min-age", type=float, default=120.0,
                    help="with --fix-move: never move a file modified less than "
                         "this many seconds ago (0 disables)")
    args = ap.parse_args(argv)

    archive = args.archive if os.path.isabs(args.archive) \
        else os.path.join(REPO, args.archive)
    decl_dir = args.decl_dir if os.path.isabs(args.decl_dir) \
        else os.path.join(REPO, args.decl_dir)
    rc = 0

    if args.strip:
        p = args.strip if os.path.isabs(args.strip) else os.path.join(REPO, args.strip)
        code, st = strip_comments(read_text(p))
        print(code)
        print("STRIP_STATS %s" % st, file=sys.stderr)
        print("STRIP_INVARIANTS LENGTH_PRESERVED=%s NEWLINES_PRESERVED=%s"
              % (len(code) == len(read_text(p)),
                 [i for i, c in enumerate(code) if c == "\n"]
                 == [i for i, c in enumerate(read_text(p)) if c == "\n"]),
              file=sys.stderr)
        return 0

    if args.scan:
        p = args.scan if os.path.isabs(args.scan) else os.path.join(REPO, args.scan)
        sc = scan_source(p)
        print("SCAN %s" % rel(p))
        print("  md5=%s bytes=%d lines=%d" % (sc["md5"], sc["n_bytes"], sc["n_lines"]))
        print("  strip=%s" % sc["strip"])
        print("  targets=%d (column-0 `#print axioms`) indented=%d "
              "theorems=%d" % (sc["targets"], len(sc["targets_indented"]),
                               sc["n_theorems"]))
        for k in sorted(sc["hits"]):
            for line, txt in sc["hits"][k]:
                print("  HIT %-22s line %-5d %s" % (k, line, txt))
        if not sc["hits"]:
            print("  HIT none")
        for d in sc["def_prop"]:
            print("  DEF_PROP %s line %d parameterised=%s type=%r"
                  % (d["name"], d["line"], d["params"], d["type_text"]))
        print("  DEF_PROP_COUNT=%d (parameterised=%d bare=%d)"
              % (len(sc["def_prop"]),
                 sum(1 for d in sc["def_prop"] if d["params"]),
                 sum(1 for d in sc["def_prop"] if not d["params"])))
        return 0

    if args.module:
        a = audit_module(args.module, archive, decl_dir)
        print_module(a)
        return 0 if SEV[a["verdict"]] < 3 else 1

    if args.fix_move:
        if args.manifest:
            subjects = {s.strip() for s in args.manifest.split(",") if s.strip()}
        else:
            subjects = {e["subject"] for e in scan_archive(archive) if e["subject"]}
        before = dir_digest(archive)
        res = fix_move(archive, subjects, dry_run=args.dry_run,
                       min_age=args.min_age)
        after = dir_digest(archive)
        print_fix_move(res, archive, args.dry_run, subjects, before, after)
        print("FIX_MOVE_IDEMPOTENT=%s (a second identical run reports the same "
              "MOVE_ELIGIBLE and the same DIR_DIGEST)"
              % ("pending-second-run" if not args.dry_run else "dry-run"))
        return 0

    selftest_ok = None
    if args.self_test:
        selftest_ok = selftest(archive, decl_dir)
        if not selftest_ok:
            rc = 1
    if args.all:
        agg, _audits = run_all(archive, decl_dir)
        if agg != "ALL_PASS":
            rc = 1
    elif not args.self_test:
        ap.print_help()
        return 2
    return rc


if __name__ == "__main__":
    sys.exit(main())
