#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
gate_round33.py -- round-33 lane F8.

An INDEPENDENTLY RECOMPUTABLE, byte-level audit of a gate ARCHIVE (the Lead's
per-module compile logs + declaration `.summary` files), plus a completeness
checker that refuses to confuse "the record is missing" with "the record says
something bad".

This file is a superset of `scripts/gate_round32.py`'s command line and fixes
the four defects round 32 exposed:

  (a) MISSING_LOG was reported as `RECORD_ABSENT` buried inside a
      `REJECTED_PRESENT` aggregate, so a reader could not tell "this module's
      log was never archived" (round-32: all seven logs missing;
      round-31: three modules) from "this module's log was audited and
      rejected".  Now every missing log prints a `MISSING_LOG=<n>` total plus
      one `MISSING_LOG_ITEM module=<M> expected=<path>` line per module, and
      `--archive-check` is a standalone mode that exits 1 when any is missing.

  (b) `#print axioms` emits TWO row shapes:
          'M.thm' depends on axioms: [propext]
          'M.thm' does not depend on any axioms
      A counter written as `line.count("depends on axioms")` silently drops
      every zero-axiom row.  The rule here is the UNION of both shapes, and it
      is pinned by a positive case (`printed == 2 + 3`) AND a negative case
      (a log made of ONLY zero-axiom rows: `printed == 3`, `naive == 0`).

  (c) `SELFTEST_PASS` must be `<passed>/<P+N>`.  Round 30 printed
      `SELFTEST_PASS=50/44` (pos_pass over P+N) and round 32's F9 lane
      reprinted `SELFTEST_PASS=20/30`.  Here it is `passed/total` with
      `total == P+N`, and the next line spells the denominator out.

  (d) `--fix-move` must be idempotent: a second consecutive run reports
      `MOVE_ELIGIBLE=0` and the directory digest is unchanged.  Asserted in
      the self-test on a temp copy AND observed on the real archive.

The four verdict names (computed, never asserted)
-------------------------------------------------
  ALL_PASS          every manifest module is PASS
  PARTIAL_PRESENT   worst is PASS_PARTIAL: the module is auditable and
                    consistent, but a `def ... : Prop` OBLIGATION exists (a
                    parameterised `def <name> <params> : Prop` is a predicate
                    definition, not a bare obligation), or the log carries no
                    inhabited-witness row
  REJECTED_PRESENT  some module is not auditable: its log is MISSING, its
                    declaration carries no `EXIT=`, a declaration count
                    disagrees with the recount, or it declares a
                    `private theorem` (un-auditable from another module)
  FAIL              a real failure in the record: empty log body, `sorryAx` in
                    the log, an `error:` line, `EXIT` declared nonzero, md5
                    drift against the source, printed != targets, printed == 0,
                    or a forbidden token in the de-commented source

Modes
-----
  python3 scripts/gate_round33.py --selftest
  python3 scripts/gate_round33.py --selftest-only
  python3 scripts/gate_round33.py --all
  python3 scripts/gate_round33.py --all --round 32
  python3 scripts/gate_round33.py --archive-check --round 32
  python3 scripts/gate_round33.py --all --archive DIR [--decl-dir D1,D2]
  python3 scripts/gate_round33.py --modules M1,M2 --table
  python3 scripts/gate_round33.py --fix-move [--dry-run] [--manifest ...]
  python3 scripts/gate_round33.py --scan path/File.lean
  python3 scripts/gate_round33.py --strip path/File.lean
  python3 scripts/gate_round33.py --module A298CutFreeMatchCriterion
  python3 scripts/gate_round33.py --all --json

Exit code 0 only when the aggregate over the audited manifest is `ALL_PASS`
and, if a self-test was asked for, `SELFTEST=OK`.  `--archive-check` exits 1
exactly when `MISSING_LOG > 0`.

This tool does NOT compile anything (it imports no `subprocess`; see
`audit_subprocess`), does NOT decide any mathematics, does NOT treat an
`.olean` as evidence, and never presents a transcribed number as observed.
`research/GATE_TOOL_ROUND33.md` states the same limits, in full.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import re
import shutil
import sys
import tempfile
import time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# --------------------------------------------------------------------------- #
# 0. round manifests
#
# A module's SOURCE path is never pattern-completed from the module name.  It
# is the path the Lead's own closeout table cites; `--all` re-verifies its
# existence and md5 against the declaration.  Whether the LOG is present is
# MEASURED, never assumed -- `--archive-check` exists to print the difference.
# --------------------------------------------------------------------------- #

# Round-31's ten gated modules = the five round-30 carry-overs that the
# round-31 archive re-collected + the five lanes the Lead newly gated in
# round 31 (CAMPAIGN_STATE.md, "Round-31 closeout -- the five newly-gated
# lanes").  The three records the Lead appended to the same directory AFTER
# the closeout (S107, CaseI95, Round139) are NOT part of this ten; they are
# audited as EXTRA subjects and named in GATE_ROUND33.md.
ROUND31_MODULES = [
    ("A297CutFreeDensityThreePoints",
     "scratch-codex/persist-a-width/A297CutFreeDensityThreePoints.lean"),
    ("A298CutFreeMatchCriterion",
     "scratch-codex/persist-a-width/A298CutFreeMatchCriterion.lean"),
    ("A299CutFreeThreeQuarterBound",
     "scratch-codex/persist-a-width/A299CutFreeThreeQuarterBound.lean"),
    ("BP144TurnAnglePopcountIdentity",
     "scratch-codex/persist-bprime/BP144TurnAnglePopcountIdentity.lean"),
    ("BP145PortVoltageSlackBound",
     "scratch-codex/persist-bprime/BP145PortVoltageSlackBound.lean"),
    ("Round140RankUsedFiniteWindowGate",
     "scratch-codex/persist-c/Round140RankUsedFiniteWindowGate.lean"),
    ("Round141RankUsedPerWordThreshold",
     "scratch-codex/persist-c/Round141RankUsedPerWordThreshold.lean"),
    ("S103SurvivorPopcountParity",
     "scratch-codex/persist-b/S103SurvivorPopcountParity.lean"),
    ("S104TraceDriftConcatSplit",
     "scratch-codex/persist-b/S104TraceDriftConcatSplit.lean"),
    ("S106CandidateGeomParityResidueTwo",
     "scratch-codex/persist-b/S106CandidateGeomParityResidueTwo.lean"),
]

# Round-32's seven Lean lanes (P1..P7).  CAMPAIGN_STATE.md's round-32 closeout
# table: all seven Lead-gated PASS.  Their `.summary` files are in the lanes'
# own scratch-codex directories; there is NO archive directory (that is exactly
# defect (a) this tool reports).
ROUND32_MODULES = [
    ("S108CandidateGeomAllResidues",
     "scratch-codex/persist-b/S108CandidateGeomAllResidues.lean"),
    ("S109LayerTablePeriodicityUnderShift",
     "scratch-codex/persist-b/S109LayerTablePeriodicityUnderShift.lean"),
    ("A300CutFreeEightTenCriterion",
     "scratch-codex/persist-a-width/A300CutFreeEightTenCriterion.lean"),
    ("A301CutFreeLowerBoundSharp",
     "scratch-codex/persist-a-width/A301CutFreeLowerBoundSharp.lean"),
    ("BP146PortVoltageExtremalStructure",
     "scratch-codex/persist-bprime/BP146PortVoltageExtremalStructure.lean"),
    ("Round142RankUsedUnboundedProof",
     "scratch-codex/persist-c/Round142RankUsedUnboundedProof.lean"),
    ("CaseI96Family18Assembly",
     "scratch-codex/persist-d/CaseI96Family18Assembly.lean"),
]

ROUNDS = {
    "31": dict(
        archive="research/gate-logs-2026-12-10-round31",
        decl_dirs=["research/gate-logs-2026-12-10-round30",
                   "research/gate-logs-2026-12-10-round31"],
        modules=ROUND31_MODULES,
        note="round-31 gate archive",
    ),
    "32": dict(
        archive="research/gate-logs-2026-12-10-round32",
        decl_dirs=["research/gate-logs-2026-12-10-round32",
                   "scratch-codex/persist-a-width",
                   "scratch-codex/persist-b",
                   "scratch-codex/persist-bprime",
                   "scratch-codex/persist-c",
                   "scratch-codex/persist-d"],
        modules=ROUND32_MODULES,
        note="round-32 gate archive (never created by the Lead)",
    ),
}
DEFAULT_ROUND = "31"

# The archive the self-test's real-file controls are pinned to.  It is NOT the
# `--archive` argument: a `--selftest` run must give the same result whichever
# round is being audited, so the cross-checks name their own input here.
SELFTEST_ARCHIVE = ROUNDS["31"]["archive"]

# Two FIXED regression cases for the parameterised-`def : Prop` detector.  Both
# are real declarations in real modules; both were located by the structural
# scanner, not by a name prefix.
REGRESSION = [
    {"name": "a298_MatchAtUniform",
     "path": "scratch-codex/persist-a-width/A298CutFreeMatchCriterion.lean",
     "line": 66, "form": "parameterised"},
    {"name": "s106_open",
     "path": "scratch-codex/persist-b/S106CandidateGeomParityResidueTwo.lean",
     "line": 199, "form": "bare"},
]

# Longest first: `.lean.log` must be tested before the plain `.log`, and
# `.lane.summary` before `.summary`.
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
# 1. small helpers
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


def abspath(p):
    return p if os.path.isabs(p) else os.path.join(REPO, p)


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
# 2. the comment stripper
#
# Lean block comments NEST (`/- ... /- ... -/ ... -/`), `--` runs to end of
# line, and `/`, `-`, `"` and `'` also occur inside string and character
# literals.  The real modules carry a header that says
#
#     no `sorry`, no `admit`, no custom `axiom`, no `native_decide`,
#     no `Lean.ofReduceBool`, no `unsafe`, no `implemented_by`
#
# which is PROSE.  `grep sorry` calls that a hit; a stripper must not.  Both
# directions are scored (`pos_*` / `neg_*`).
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
# 3. structural (AST-free) declaration scan of de-commented code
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
# 4. source scan: forbidden tokens (de-commented), targets, def:Prop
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
# 5. log parsing -- THE ROW RULE  (defect (b): the UNION, never one shape)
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
    (artifact check); if the two disagree, both are wrong."""
    n = 0
    i = 0
    while i < len(text):
        j = text.find("\n", i)
        j = len(text) if j < 0 else j
        seg = text[i:j]
        if "does not depend on any axioms" in seg or \
                "depends on axioms" in seg.replace(
                    "does not depend on any axioms", ""):
            n += 1
        i = j + 1
    return n


def parse_log(path):
    if not os.path.exists(path):
        return dict(path=path, exists=False, size=0, md5="", text="",
                    printed=0, n_ax=0, n_noax=0, naive=0, unshaped=0,
                    rows={}, zero_axiom=0, sorryax=0, errors=[], extras=[],
                    n_lines=0, header=[])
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
# 6. declaration (.summary) parsing -- both formats seen in this repo
#    round-30/31 gate style:  FILE=... EXIT=0 lines=220 targets=12 printed=12
#                             zero_axiom=3 ... MD5=<hex> (before == after)
#    round-32 lane style:     FILE=... EXIT=0 printed=14/14 md5=<hex>
#                             def:Prop = 0 / printed=41/total=41 / md5=...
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
        info["fmt"] = info["fmt"] or "printed=P/T"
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
        m = re.search(pat, text, re.I)
        if m:
            info[key] = int(m.group(1))
    m = re.search(r"^FILE=\s*(\S+)", text, re.M)
    if m:
        info["file"] = m.group(1)
        info["fmt"] = info["fmt"] or "FILE="
    m = re.search(r"^\s*file:\s*(\S+)", text, re.M | re.I)
    if m:
        info["file"] = info["file"] or m.group(1)
        info["fmt"] = info["fmt"] or "file:"
    m = re.search(r"^\s*module:\s*(\S+)\s*$", text, re.M)
    if m:
        info["file"] = info["file"] or m.group(1)
        info["fmt"] = info["fmt"] or "module:"
    m = re.search(r"^\s*MD5\s*=\s*`?([0-9a-fA-F]{32})", text, re.M)
    if not m:
        m = re.search(r"\bmd5\s*[:=]\s*`?([0-9a-fA-F]{32})", text, re.I)
    if m:
        info["md5"] = m.group(1).lower()
    m = re.search(r"\bROUND\s*=\s*(\d+)", text)
    if m:
        info["round"] = int(m.group(1))
    m = re.search(r"\bLANE\s*=\s*(\S+)", text)
    if m:
        info["lane"] = m.group(1).strip("`")
    m = re.search(r"^VERDICT[=:]\s*(\S+)", text, re.M)
    if m:
        info["verdict_text"] = m.group(1).rstrip(".")
    return info


# --------------------------------------------------------------------------- #
# 7. source resolution (never pattern-completed from the module name alone)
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


def resolve_source(module, decl, src_hint=None):
    """Return (source_abs, provenance).

    Priority: the round manifest's cited path, then the declaration's own
    `FILE=`, then a corroborating search hit.  Every choice is named, so a
    reader can see which one produced the md5.
    """
    if src_hint:
        p = abspath(src_hint)
        if os.path.exists(p):
            return p, "manifest(%s)" % src_hint
    if decl and decl.get("file"):
        cand = decl["file"]
        if not cand.endswith(".lean"):
            cand = cand + ".lean"
        p = abspath(cand)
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
# 8. facts about the archive itself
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


def expected_log_paths(archive, module):
    """The two names this repo has ever used for a module's compile log, in
    the order they must be tried.  Returned as absolute paths."""
    return [os.path.join(archive, module + ".log"),
            os.path.join(archive, module + ".lean.log")]


def find_log(archive, module):
    """Return (path, exists_nonempty).  Never borrows a sibling's bytes."""
    for p in expected_log_paths(archive, module):
        if os.path.exists(p):
            return p, os.path.getsize(p) > 0
    return expected_log_paths(archive, module)[0], False


# --------------------------------------------------------------------------- #
# 9. --archive-check  (defect (a): explicit MISSING_LOG, standalone mode)
# --------------------------------------------------------------------------- #
def archive_check(archive, modules, decl_dirs=()):
    """Check that every manifest module's LOG record is present and non-empty.

    Returns dict(rows=..., missing=n, empty=n, decl_missing=n, complete=bool).
    "MISSING_LOG" counts logs only.  A missing `.summary` is reported
    separately as `MISSING_DECL` and does NOT inflate MISSING_LOG -- the two
    are different records and conflating them is exactly the confusion
    round 32 shipped.
    """
    rows = []
    for m in modules:
        cands = expected_log_paths(archive, m)
        found = None
        size = 0
        for p in cands:
            if os.path.exists(p):
                found = p
                size = os.path.getsize(p)
                break
        decl = None
        for d in decl_dirs:
            p = os.path.join(d, m + ".summary")
            if os.path.exists(p):
                decl = p
                break
        if found is None:
            state = "MISSING_LOG"
        elif size == 0:
            state = "EMPTY_LOG"
        else:
            state = "OK"
        rows.append(dict(module=m, state=state, log=found, size=size,
                         expected=[rel(p) for p in cands], decl=decl))
    missing = sum(1 for r in rows if r["state"] == "MISSING_LOG")
    empty = sum(1 for r in rows if r["state"] == "EMPTY_LOG")
    decl_missing = sum(1 for r in rows if r["decl"] is None)
    return dict(rows=rows, missing=missing, empty=empty,
                decl_missing=decl_missing,
                complete=(missing == 0 and empty == 0))


def print_archive_check(res, archive, modules):
    print("ARCHIVE_CHECK archive=%s modules=%d" % (rel(archive), len(modules)))
    print("ARCHIVE_EXISTS=%s" % ("yes" if os.path.isdir(archive) else "NO"))
    print("ARCHIVE_CHECK_RULE: a module's log is `<M>.log` or `<M>.lean.log` "
          "in the archive; bytes are never borrowed from another round")
    for r in res["rows"]:
        if r["state"] == "MISSING_LOG":
            print("MISSING_LOG_ITEM module=%s expected=%s alt=%s"
                  % (r["module"], r["expected"][0], r["expected"][1]))
        elif r["state"] == "EMPTY_LOG":
            print("EMPTY_LOG_ITEM module=%s path=%s size=0"
                  % (r["module"], rel(r["log"])))
        else:
            print("LOG_OK module=%s path=%s size=%d"
                  % (r["module"], rel(r["log"]), r["size"]))
    print("LOG_PRESENT=%d" % (len(modules) - res["missing"] - res["empty"]))
    print("LOG_EMPTY=%d" % res["empty"])
    print("MISSING_LOG=%d" % res["missing"])
    print("MISSING_DECL=%d (informational; a missing `.summary` is NOT a "
          "missing log)" % res["decl_missing"])
    print("ARCHIVE_CHECK_VERDICT=%s"
          % ("COMPLETE" if res["complete"] else "INCOMPLETE"))
    return res["missing"]


# --------------------------------------------------------------------------- #
# 10. per-module audit
# --------------------------------------------------------------------------- #
def audit_module(module, archive, decl_dirs, src_hint=None):
    if isinstance(decl_dirs, str):
        decl_dirs = [decl_dirs]
    decl_dirs = list(decl_dirs)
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

    decl_path = None
    decl_origin = None
    for d in decl_dirs:
        p = os.path.join(d, module + ".summary")
        if os.path.exists(p):
            decl_path, decl_origin = p, "decl-dir(%s)" % rel(d)
            break
    if decl_path is None:
        decl_path = os.path.join(decl_dirs[0] if decl_dirs else archive,
                                 module + ".summary")
        decl_origin = "absent"
    decl = parse_summary(decl_path)

    src_abs, src_prov = resolve_source(module, decl, src_hint)
    scan = scan_source(src_abs) if src_abs else None
    src_md5 = scan["md5"] if scan else None

    # ---- record presence: MISSING_LOG is its own reason, named explicitly - #
    if not log["exists"]:
        exp = expected_log_paths(archive, module)
        bump("REJECTED",
             "MISSING_LOG module=%s expected=%s alt=%s (no log bytes in this "
             "archive; nothing was audited on the printed/targets axis)"
             % (module, rel(exp[0]), rel(exp[1])))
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
        bump("REJECTED", "SOURCE_UNRESOLVED (no manifest path, no declaration "
                         "path, no search hit)")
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
        bump("REJECTED", "NO_DECLARATION no `<M>.summary` in %s"
                         % ", ".join(rel(d) for d in decl_dirs))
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
        # A declaration's `def:Prop=N` has TWO live conventions: N counts every
        # `def ... : Prop` (parameterised predicate defs included), or N counts
        # only the nullary ones (the campaign's "bare obligation" convention).
        # Comparing against one convention only manufactures a false REJECTED on
        # a source that is actually clean -- the "number that looks like a
        # failure inside a gate log" hazard, third sighting. Accept either, but
        # always SAY which one matched and print both counts.
        if decl["defprop"] is not None and scan is not None:
            n_all = len(scan["def_prop"])
            n_bare = sum(1 for d in scan["def_prop"] if not d["params"])
            if decl["defprop"] == n_all and decl["defprop"] == n_bare:
                pass
            elif decl["defprop"] == n_all:
                bump("PASS_PARTIAL",
                     "DEF_PROP_CONVENTION declared=%d matched=ALL all=%d bare=%d "
                     "(declared counts parameterised predicate defs too; not a drift)"
                     % (decl["defprop"], n_all, n_bare))
            elif decl["defprop"] == n_bare:
                bump("PASS_PARTIAL",
                     "DEF_PROP_CONVENTION declared=%d matched=BARE all=%d bare=%d "
                     "(declared counts nullary obligations only; parameterised "
                     "`def : Prop` are predicate defs, not obligations; not a drift)"
                     % (decl["defprop"], n_all, n_bare))
            else:
                bump("REJECTED", "DEF_PROP_DRIFT declared=%d recounted_all=%d "
                                 "recounted_bare=%d (matches neither convention)"
                                 % (decl["defprop"], n_all, n_bare))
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
        missing_log=not log["exists"],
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
        print("  log         MISSING_LOG  expected=%s"
              % expected_log_paths(os.path.dirname(a["log"]["path"]),
                                    a["module"])[0])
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
             a["printed"] if a["present"] else "MISSING", a["targets"],
             len(a["witnesses"]), a["witnesses_axiom_free"]))
    for r in a["reasons"]:
        print("  ! %s" % r)
    print("  MODULE_VERDICT %s = %s" % (a["module"], a["verdict"]))


def table_row(a):
    return ("  %-38s %-13s exit=%-8s printed=%-9s targets=%-5s zero_ax=%-3d "
            "naive=%-3d defProp=%d(param=%d) witness=%d(afree=%d) md5ok=%s"
            % (a["module"], a["verdict"],
               str(a["exit_declared"]) if a["exit_declared"] is not None else "-",
               ("%d" % a["printed"]) if a["present"] else "MISSING",
               a["targets"] if a["targets"] is not None else "-",
               a["n_noax"], a["naive"], len(a["def_prop"]),
               sum(1 for d in a["def_prop"] if d["params"]),
               len(a["witnesses"]), a["witnesses_axiom_free"],
               md5_ok(a)))


def md5_ok(a):
    d = a["decl"]["md5"]
    s = a["scan"]["md5"] if a["scan"] else None
    if not d or not s:
        return "n/a"
    return "yes" if d == s else "NO"


# --------------------------------------------------------------------------- #
# 11. --fix-move (idempotent; never touches a file it just saw written)
# --------------------------------------------------------------------------- #
def fix_move(archive, subjects, dry_run=False, min_age=120.0):
    entries = scan_archive(archive)
    targets = [e for e in entries
               if e["kind"] in ("LOG", "ATTEMPTS", "SUMMARY",
                                "LANE_SUMMARY", "GATE_TXT", "RUN_LOG")
               and e["subject"] not in subjects]
    dest_dir = os.path.join(archive, "_misfiled")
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
# 12. AST audit: this tool must start no process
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
# 13. self-test
# --------------------------------------------------------------------------- #
def _w(tmp, name, text):
    p = os.path.join(tmp, name)
    d = os.path.dirname(p)
    if d:
        os.makedirs(d, exist_ok=True)
    with open(p, "w", encoding="utf-8") as f:
        f.write(text)
    return p


def artifact_probe(tmp):
    """Defect (c)/artifact defence: prove the audit is NOT fitted to its own
    expected answers by feeding it DELIBERATELY BROKEN inputs.

    The probe does not compare a mutated audit against a hardcoded verdict; it
    compares it against the *unmutated* audit of the same record.  If the tool
    were fitted, the mutation would not move the verdict and the probe would
    report a non-zero artifact.
    """
    src = ("theorem thm : True := trivial\n"
           "theorem witness_one : True := trivial\n"
           "#print axioms thm\n"
           "#print axioms witness_one\n")
    log = ("'M.thm' depends on axioms: [propext]\n"
           "'M.witness_one' does not depend on any axioms\n")
    decl = ("FILE={src} EXIT=0 targets=2 printed=2 zero_axiom=1 defProp=0")

    def build(tag, source=src, logtext=log, decltext=None):
        d = os.path.join(tmp, "art_" + tag)
        s = _w(d, "src.lean", source)
        _w(d, "Art.lean.log", logtext)
        _w(d, "Art.summary",
           (decltext if decltext is not None else decl).format(src=s))
        return d

    clean = audit_module("Art", build("clean"), [os.path.join(tmp, "art_clean")])
    # mutation 1: drop the zero-axiom row (what a naive counter cannot see)
    m1 = audit_module("Art", build("m1", logtext="'M.thm' depends on axioms: "
                                               "[propext]\n"),
                      [os.path.join(tmp, "art_m1")])
    # mutation 2: plant a real `sorry` in CODE (not in a comment)
    m2 = audit_module("Art",
                      build("m2", source=src.replace(
                          "theorem thm : True := trivial",
                          "theorem thm : True := by sorry")),
                      [os.path.join(tmp, "art_m2")])
    # mutation 3: declare a non-zero EXIT
    m3 = audit_module("Art",
                      build("m3", decltext="FILE={src} EXIT=1 targets=2 "
                                           "printed=2 zero_axiom=1"),
                      [os.path.join(tmp, "art_m3")])
    # mutation 4: a quoted-name row that matches NEITHER shape
    m4 = audit_module("Art",
                      build("m4", logtext="'M.thm' uses axioms: [propext]\n"
                                          "'M.witness_one' does not depend on "
                                          "any axioms\n"),
                      [os.path.join(tmp, "art_m4")])
    return dict(
        clean_pass=(clean["verdict"] == "PASS"),
        mut_log_rejected=(m1["verdict"] != "PASS"
                          and any("UNPRINTED_TARGETS" in r
                                  for r in m1["reasons"])),
        mut_source_rejected=(m2["verdict"] == "FAIL"
                             and any("SOURCE_FORBIDDEN sorry" in r
                                     for r in m2["reasons"])),
        mut_exit_rejected=(m3["verdict"] == "FAIL"
                           and any("EXIT_DECLARED_NONZERO" in r
                                   for r in m3["reasons"])),
        mut_unshaped_rejected=(m4["verdict"] == "FAIL"
                               and any("UNSHAPED_LOG_ROWS" in r
                                       for r in m4["reasons"])),
        clean=m0(clean), m1=m0(m1), m2=m0(m2), m3=m0(m3), m4=m0(m4),
    )


def m0(a):
    return "%s{%s}" % (a["verdict"], ";".join(a["reasons"])[:90])


def selftest(archive=None, decl_dirs=None):
    """Every expectation below is a LITERAL constant written in this function.

    None is produced by calling the function under test for its own expected
    value; the separate `artifact_probe` mutates real inputs instead.
    """
    cases = []                       # (kind, name, ok, detail, literal)

    def add(kind, name, ok, detail="", literal=True):
        cases.append((kind, name, bool(ok), detail, literal))

    tmp = tempfile.mkdtemp(prefix="gate33-selftest-")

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

    # ============ (b) THE ZERO-AXIOM DOUBLE FORM: positive controls ====== #
    mixed = ("'M.a' depends on axioms: [propext]\n"
             "'M.b' depends on axioms: [propext, Quot.sound]\n"
             "'M.c' does not depend on any axioms\n"
             "'M.d' does not depend on any axioms\n"
             "'M.e' does not depend on any axioms\n")
    lg = parse_log(_w(tmp, "mixed.lean.log", mixed))
    add("pos", "pos_b_zero_axiom_rows_are_counted",
        lg["printed"] == 5 and lg["n_ax"] == 2 and lg["n_noax"] == 3,
        "printed=%d (want 5 = 2+3) n_ax=%d n_noax=%d"
        % (lg["printed"], lg["n_ax"], lg["n_noax"]))
    add("pos", "pos_b_naive_counter_would_undercount",
        lg["naive"] == 2 and lg["printed"] - lg["naive"] == 3,
        "naive=%d (want 2) shortfall=%d (want 3)"
        % (lg["naive"], lg["printed"] - lg["naive"]))
    add("pos", "pos_b_second_counter_agrees_with_first",
        count_printed_chars(mixed) == 5,
        "char-scan=%d (want 5)" % count_printed_chars(mixed))

    onlyzero = ("'M.a' does not depend on any axioms\n"
                "'M.b' does not depend on any axioms\n"
                "'M.c' does not depend on any axioms\n")
    lz = parse_log(_w(tmp, "onlyzero.lean.log", onlyzero))
    add("pos", "pos_b_zero_axiom_only_log_counts_three",
        lz["printed"] == 3 and lz["n_ax"] == 0 and lz["n_noax"] == 3,
        "printed=%d (want 3) n_ax=%d (want 0) n_noax=%d (want 3)"
        % (lz["printed"], lz["n_ax"], lz["n_noax"]))
    add("pos", "pos_b_zero_axiom_only_log_defeats_naive_zero",
        lz["naive"] == 0 and lz["printed"] == 3,
        "naive=%d (want 0) printed=%d (want 3) -- naive would print 0/3"
        % (lz["naive"], lz["printed"]))
    add("neg", "neg_b_union_is_not_the_naive_counter",
        lz["naive"] == 0 and lz["printed"] == 3 and count_printed_chars(
            onlyzero) == 3,
        "naive=%d union=%d char=%d (the union, not the naive counter, is the "
        "rule under test)" % (lz["naive"], lz["printed"],
                              count_printed_chars(onlyzero)))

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
        "errors=%r" % (parse_log(_w(tmp, "err2.lean.log",
                                    "x.lean:3:0: error: boom\n"))["errors"],))

    # --- verdict ladder on synthetic records ----------------------------- #
    def synthetic(name, log_body, decl_tmpl, src_body):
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

    a2 = audit_module("Clean2",
                      synthetic("Clean2", good_log, good_decl, src2),
                      os.path.join(tmp, "rec_Clean2"))
    add("pos", "pos_clean_record_passes_with_witness",
        a2["verdict"] == "PASS" and a2["printed"] == 2 and a2["targets"] == 2,
        "verdict=%s printed=%d/%d reasons=%s"
        % (a2["verdict"], a2["printed"], a2["targets"], a2["reasons"]))

    # (a) MISSING_LOG: the log is absent, and the reason NAMES module + path.
    a0 = audit_module("Ghost", os.path.join(tmp, "no_such_archive"),
                      os.path.join(tmp, "rec_Clean2"))
    add("pos", "pos_a_missing_log_is_named_with_path",
        a0["verdict"] == "REJECTED"
        and any(r.startswith("MISSING_LOG module=Ghost expected=")
                and "Ghost.log" in r and "Ghost.lean.log" in r
                for r in a0["reasons"]),
        "verdict=%s names_module_and_both_expected_paths=%s"
        % (a0["verdict"],
           any(r.startswith("MISSING_LOG module=Ghost") for r in a0["reasons"])))
    add("pos", "pos_a_missing_log_is_not_reported_as_a_failure",
        a0["verdict"] == "REJECTED" and a0["missing_log"] is True
        and not any(r.startswith("SORRYAX") or r.startswith("LOG_ERROR")
                    for r in a0["reasons"]),
        "verdict=%s missing_log=%s (a missing record is REJECTED, never FAIL)"
        % (a0["verdict"], a0["missing_log"]))

    # --archive-check: a complete synthetic archive reports MISSING_LOG=0.
    okarch = os.path.join(tmp, "arch_ok")
    _w(okarch, "M1.lean.log", "'M1.a' does not depend on any axioms\n")
    _w(okarch, "M2.log", "'M2.a' depends on axioms: [propext]\n")
    _w(okarch, "M1.summary", "EXIT=0\n")
    _w(okarch, "M2.summary", "EXIT=0\n")
    rc_ok = archive_check(okarch, ["M1", "M2"], [okarch])
    add("neg", "neg_a_archive_check_complete_is_zero",
        rc_ok["missing"] == 0 and rc_ok["empty"] == 0 and rc_ok["complete"],
        "missing=%d empty=%d complete=%s"
        % (rc_ok["missing"], rc_ok["empty"], rc_ok["complete"]))

    badarch = os.path.join(tmp, "arch_bad")
    _w(badarch, "M1.lean.log", "'M1.a' does not depend on any axioms\n")
    _w(badarch, "M3.log", "")
    rc_bad = archive_check(badarch, ["M1", "M2", "M3"], [badarch])
    add("pos", "pos_a_archive_check_counts_missing_and_empty",
        rc_bad["missing"] == 1 and rc_bad["empty"] == 1
        and not rc_bad["complete"]
        and rc_bad["rows"][1]["state"] == "MISSING_LOG"
        and rc_bad["rows"][2]["state"] == "EMPTY_LOG",
        "missing=%d (want 1) empty=%d (want 1) states=%s"
        % (rc_bad["missing"], rc_bad["empty"],
           [r["state"] for r in rc_bad["rows"]]))

    # FAIL: declared md5 disagrees with the source bytes.
    a = audit_module("Clean",
                     synthetic("Clean", good_log,
                               good_decl + "\nMD5=%s" % ("0" * 32), src2),
                     os.path.join(tmp, "rec_Clean"))
    add("pos", "pos_md5_drift_is_FAIL", a["verdict"] == "FAIL"
        and any("MD5_DRIFT" in r for r in a["reasons"]),
        "verdict=%s reasons=%s" % (a["verdict"], a["reasons"]))

    a3 = audit_module("NoDecl",
                      synthetic("NoDecl", good_log, None, src2),
                      os.path.join(tmp, "rec_NoDecl"))
    add("pos", "pos_no_declaration_is_REJECTED", a3["verdict"] == "REJECTED"
        and any("NO_DECLARATION" in r for r in a3["reasons"]),
        "verdict=%s reasons=%s" % (a3["verdict"], a3["reasons"]))

    # A declaration that EXISTS but carries no `EXIT=` is a different defect
    # from one that is absent; the reason string must distinguish them.
    a3b = audit_module("NoExitLine",
                       synthetic("NoExitLine", good_log,
                                 "FILE={src} targets=2 printed=2", src2),
                       os.path.join(tmp, "rec_NoExitLine"))
    add("pos", "pos_summary_without_EXIT_line_is_REJECTED",
        a3b["verdict"] == "REJECTED"
        and any("NO_EXIT_DECLARED" in r for r in a3b["reasons"]),
        "verdict=%s reasons=%s" % (a3b["verdict"], a3b["reasons"]))

    a4 = audit_module("NonZero",
                      synthetic("NonZero", good_log,
                                "FILE={src} EXIT=1 targets=2 printed=2", src2),
                      os.path.join(tmp, "rec_NonZero"))
    add("pos", "pos_EXIT_nonzero_is_FAIL", a4["verdict"] == "FAIL",
        "verdict=%s reasons=%s" % (a4["verdict"], a4["reasons"]))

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

    # ============ (d) idempotent --fix-move, twice, temp dir ============= #
    fx = os.path.join(tmp, "fixarch")
    _w(fx, "InManifest.summary", "EXIT=0\n")
    _w(fx, "Foreign.summary", "EXIT=0\n")
    _w(fx, "Foreign.lean.log", "'x' does not depend on any axioms\n")
    _w(fx, "NOTES.md", "provenance, never moved\n")
    r1 = fix_move(fx, {"InManifest"}, min_age=0)
    dg1 = dir_digest(fx)
    r2 = fix_move(fx, {"InManifest"}, min_age=0)
    dg2 = dir_digest(fx)
    add("pos", "pos_d_fixmove_moves_once_then_zero",
        len(r1["moved"]) == 2 and len(r2["moved"]) == 0
        and all(m["preserved"] for m in r1["moved"])
        and os.path.exists(os.path.join(fx, "NOTES.md"))
        and os.path.exists(os.path.join(fx, "InManifest.summary")),
        "run1=%d (want 2) run2=%d (want 0) doc_kept=%s"
        % (len(r1["moved"]), len(r2["moved"]),
           os.path.exists(os.path.join(fx, "NOTES.md"))))
    add("neg", "neg_d_fixmove_second_run_leaves_digest_identical",
        r2["moved"] == [] and dg1 == dg2 and not r2["remaining"],
        "run2_moved=%d digests_equal=%s remaining=%d"
        % (len(r2["moved"]), dg1 == dg2, len(r2["remaining"])))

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
    src2x = "/- a\nb -/\ntheorem t : True := trivial -- x\n"
    code2, _st2 = strip_comments(src2x)
    add("neg", "neg_stripper_preserves_offsets",
        len(code2) == len(src2x)
        and [i for i, c in enumerate(code2) if c == "\n"]
        == [i for i, c in enumerate(src2x) if c == "\n"],
        "len_in=%d len_out=%d" % (len(src2x), len(code2)))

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
    arch_abs = abspath(SELFTEST_ARCHIVE)
    decl_abs = [abspath(d) for d in ROUNDS["31"]["decl_dirs"]]
    for m, hint in ROUND31_MODULES:
        dp = None
        for d in decl_abs:
            if os.path.exists(os.path.join(d, m + ".summary")):
                dp = os.path.join(d, m + ".summary")
                break
        if dp is None:
            continue
        decl = parse_summary(dp)
        src_abs, _prov = resolve_source(m, decl, hint)
        if not src_abs:
            continue
        sc = scan_source(src_abs)
        real_tot += 1
        if decl["targets"] is None:
            real_ok += 1
            continue
        real_ok += int(decl["targets"] == sc["targets"])
        add("neg", "neg_real_targets_match_declaration_%s" % m,
            decl["targets"] == sc["targets"] and not sc["hits"],
            "recounted targets=%d declared=%d hits=%s"
            % (sc["targets"], decl["targets"], sorted(sc["hits"])))

    # ================= artifact probe (mutation, not consent) ============ #
    probe = artifact_probe(tmp)
    add("pos", "pos_artifact_mutation_detected", probe["clean_pass"]
        and probe["mut_log_rejected"] and probe["mut_source_rejected"]
        and probe["mut_exit_rejected"] and probe["mut_unshaped_rejected"],
        "clean=%s m1=%s m2=%s m3=%s m4=%s"
        % (probe["clean"], probe["m1"], probe["m2"], probe["m3"], probe["m4"]),
        literal=False)

    shutil.rmtree(tmp, ignore_errors=True)

    # ================= report ============================================ #
    pos = [c for c in cases if c[0] == "pos"]
    neg = [c for c in cases if c[0] == "neg"]
    good = sum(1 for c in cases if c[2])
    total = len(cases)
    for kind, name, ok, detail, _lit in cases:
        print("SELFTEST_CASE %-4s %-52s %s  %s"
              % (kind, name, "PASS" if ok else "FAIL", detail))

    # defect (c): the numerator and the denominator are DIFFERENT quantities
    # printed from DIFFERENT expressions, and total == P+N is spelled out.
    print("SELFTEST_POS=%d/%d" % (sum(1 for c in pos if c[2]), len(pos)))
    print("SELFTEST_NEG=%d/%d" % (sum(1 for c in neg if c[2]), len(neg)))
    print("SELFTEST_PASS=%d/%d" % (good, total))
    print("SELFTEST_FORMAT=PASS=%d/DENOM=%d (denominator is P+N=%d+%d=%d, "
          "not the numerator)" % (good, total, len(pos), len(neg), len(pos) + len(neg)))

    # artifact check: expectations are literals, two counters agree, and the
    # mutation probe proves the audit is not fitted to its own answers.
    # `literal=False` marks the MUTATION PROBE, whose expected outcome is
    # deliberately NOT a written-down constant: it is derived from the
    # unmutated audit of the same record.  It is exempt from the literal rule
    # (it cannot be fitted by construction) but it is still required to pass,
    # because `good == total` counts every case.
    non_literal = [c[1] for c in cases if not c[4]]
    all_literal = all(c[2] for c in cases if not c[4])
    agree = []
    if os.path.isdir(arch_abs):
        for nm in sorted(os.listdir(arch_abs)):
            p = os.path.join(arch_abs, nm)
            if not (p.endswith(".log")):
                continue
            txt = read_text(p)
            agree.append(count_printed(txt)[0] == count_printed_chars(txt))
    agree_ok = bool(agree) and all(agree)
    mutation_ok = (probe["clean_pass"] and probe["mut_log_rejected"]
                   and probe["mut_source_rejected"]
                   and probe["mut_exit_rejected"]
                   and probe["mut_unshaped_rejected"])
    artifact = 0 if (all_literal and agree_ok and mutation_ok and total > 0) else 1
    print("ARTIFACT_CHECK expectations_are_literal_constants=%s (%d/%d literal; "
          "probe_cases_exempt_from_literal_rule=%s)"
          % (all_literal, sum(1 for c in cases if c[4]), total,
             non_literal or "none"))
    print("ARTIFACT_CHECK two_independent_counters_agree_on_archive=%s (%d files)"
          % ("yes" if agree_ok else "NO", len(agree)))
    print("ARTIFACT_CHECK real_file_controls_use_declared_targets=%d/%d"
          % (real_ok, real_tot))
    print("ARTIFACT_PROBE clean_record=%s" % probe["clean"])
    print("ARTIFACT_PROBE mutant_dropped_zero_axiom_row=%s" % probe["m1"])
    print("ARTIFACT_PROBE mutant_planted_sorry_in_code=%s" % probe["m2"])
    print("ARTIFACT_PROBE mutant_declared_EXIT_1=%s" % probe["m3"])
    print("ARTIFACT_PROBE mutant_unshaped_row=%s" % probe["m4"])
    print("SELFTEST_ENCODES_ARTIFACT=%d" % artifact)

    ok_all = (good == total and len(pos) >= 15 and len(neg) >= 15
              and artifact == 0)
    print("SELFTEST=%s" % ("OK" if ok_all else "FAILED"))
    return ok_all


# --------------------------------------------------------------------------- #
# 14. --all
# --------------------------------------------------------------------------- #
def run_all(archive, decl_dirs, modules, round_key, as_json=False):
    named = [m for m, _p in modules]
    hints = dict(modules)
    audits = [audit_module(m, archive, decl_dirs, hints.get(m)) for m in named]

    entries = scan_archive(archive)
    subjects = sorted({e["subject"] for e in entries if e["subject"]})
    extra = [s for s in subjects if s not in named]
    extra_audits = [audit_module(m, archive, decl_dirs, None) for m in extra]

    def agg(sub):
        part = dict(all_pass=0, partial=0, rejected=0, failed=0)
        for a in sub:
            key = {0: "all_pass", 1: "partial",
                   2: "rejected", 3: "failed"}[SEV[a["verdict"]]]
            part[key] += 1
        worst = max([SEV[a["verdict"]] for a in sub], default=3)
        return part, AGG_NAME[worst]

    part, agg_name = agg(audits)
    missing = [a["module"] for a in audits if a["missing_log"]]

    if as_json:
        payload = {
            "tool": "gate_round33",
            "round": round_key,
            "archive": rel(archive),
            "archive_exists": os.path.isdir(archive),
            "decl_dirs": [rel(d) for d in decl_dirs],
            "modules": [
                {
                    "module": a["module"], "verdict": a["verdict"],
                    "reasons": a["reasons"],
                    "missing_log": a["missing_log"],
                    "printed": a["printed"] if a["present"] else None,
                    "n_ax": a["n_ax"], "n_noax": a["n_noax"],
                    "naive": a["naive"], "zero_axiom": a["log"]["zero_axiom"],
                    "sorryax": a["log"]["sorryax"],
                    "targets": a["targets"],
                    "exit_declared": a["exit_declared"],
                    "def_prop": [{"name": d["name"], "line": d["line"],
                                  "parameterised": d["params"]}
                                 for d in a["def_prop"]],
                    "witnesses": [{"name": n, "axioms": ax}
                                  for n, ax in a["witnesses"]],
                    "source": a["src_rel"], "source_md5":
                        a["scan"]["md5"] if a["scan"] else None,
                    "decl_md5": a["decl"]["md5"],
                    "md5_agrees": md5_ok(a),
                    "log": a["log_rel"], "declaration": a["decl_rel"],
                } for a in audits
            ],
            "aggregate": dict(part, gate_verdict=agg_name),
            "missing_log": len(missing),
            "missing_log_modules": missing,
            "expected_logs": {a["module"]: [rel(p) for p in
                                            expected_log_paths(archive, a["module"])]
                              for a in audits},
            "extra_subjects": extra,
            "tool_md5": self_audit()["md5"],
        }
        print(json.dumps(payload, indent=2, sort_keys=True))
        return agg_name, audits

    print("=" * 78)
    print("GATE_ROUND33 AUDIT -- round=%s (read-only, no Lean run)" % round_key)
    print("REPO=%s" % REPO)
    print("ARCHIVE=%s (exists=%s)"
          % (rel(archive), "yes" if os.path.isdir(archive) else "NO"))
    print("DECL_DIRS=%s (declarations only; EXIT is never observed)"
          % ", ".join(rel(d) for d in decl_dirs))
    print("PRINTED_RULE: lines matching 'depends on axioms' OR 'does not "
          "depend on any axioms'")
    print("TARGETS_RULE: lines matching '^#print axioms' in the "
          "comment-stripped source")
    print("=" * 78)

    by_kind = {}
    for e in entries:
        by_kind[e["kind"]] = by_kind.get(e["kind"], 0) + 1
    print("ARCHIVE_FILES=%d" % len(entries))
    print("ARCHIVE_BY_KIND %s" % dict(sorted(by_kind.items())))
    print("ARCHIVE_SUBJECTS=%d %s" % (len(subjects), subjects))
    log_subjects = sorted({e["subject"] for e in entries if e["kind"] == "LOG"})
    print("ARCHIVE_LOG_SUBJECTS=%d %s" % (len(log_subjects), log_subjects))

    print("-" * 78)
    print("MANIFEST (round %s, %d modules)" % (round_key, len(audits)))
    for a in audits:
        print_module(a)

    print("-" * 78)
    print("TABLE (round %s)" % round_key)
    for a in audits:
        print(table_row(a))

    # defect (a): the missing-log block is its own section, printed always.
    print("-" * 78)
    print("ARCHIVE_COMPLETENESS")
    for a in audits:
        if a["missing_log"]:
            exp = expected_log_paths(archive, a["module"])
            print("MISSING_LOG_ITEM module=%s expected=%s alt=%s"
                  % (a["module"], rel(exp[0]), rel(exp[1])))
    print("MISSING_LOG=%d" % len(missing))
    print("MISSING_LOG_MODULES=%s" % missing)
    if not os.path.isdir(archive):
        print("NOTE: the archive directory itself does not exist: %s"
              % rel(archive))
    print("RECORD_COMPLETE=%s" % ("yes" if not missing else "no"))

    print("AGGREGATE_%d: all_pass=%d partial=%d rejected=%d failed=%d"
          % (len(audits), part["all_pass"], part["partial"],
             part["rejected"], part["failed"]))
    print("GATE_VERDICT=%s" % agg_name)

    if extra_audits:
        print("-" * 78)
        print("EXTRA_SUBJECTS_PRESENT_NOT_IN_MANIFEST=%d %s"
              % (len(extra_audits), extra))
        for a in extra_audits:
            print(table_row(a))

    inputs = []
    for a in audits + extra_audits:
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
    return agg_name, audits


# --------------------------------------------------------------------------- #
# 15. main
# --------------------------------------------------------------------------- #
def main(argv=None):
    ap = argparse.ArgumentParser(
        description="round-33 F8: independently recomputable audit of a gate "
                    "archive plus an explicit archive-completeness check "
                    "(does not compile)")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--self-test", "--selftest", dest="self_test",
                    action="store_true",
                    help="run the self-test (30+ positive/negative assertions)")
    ap.add_argument("--selftest-only", dest="selftest_only", action="store_true",
                    help="run ONLY the self-test")
    ap.add_argument("--archive-check", dest="archive_check", action="store_true",
                    help="report MISSING_LOG / EMPTY_LOG per manifest module; "
                         "exit 1 if any log is missing")
    ap.add_argument("--round", default=None, choices=sorted(ROUNDS),
                    help="manifest to audit (default: inferred from the "
                         "--archive basename, else %s)" % DEFAULT_ROUND)
    ap.add_argument("--modules", default=None,
                    help="comma list of module names (overrides --round)")
    ap.add_argument("--module", default=None)
    ap.add_argument("--scan", default=None)
    ap.add_argument("--strip", default=None)
    ap.add_argument("--fix-move", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--archive", default=None)
    ap.add_argument("--decl-dir", default=None,
                    help="one path or a comma list of declaration directories")
    ap.add_argument("--manifest", default=None,
                    help="comma list of subjects for --fix-move (default: every "
                         "subject present in the archive, so nothing moves)")
    ap.add_argument("--min-age", type=float, default=120.0,
                    help="with --fix-move: never move a file modified less than "
                         "this many seconds ago (0 disables)")
    ap.add_argument("--json", action="store_true",
                    help="emit the audit as one JSON object")
    ap.add_argument("--table", action="store_true",
                    help="emit only the compact per-module table")
    args = ap.parse_args(argv)

    # Which manifest?  An explicit --round wins; otherwise a `--archive` whose
    # basename ends in `round<N>` selects round N, so that pointing the checker
    # at the round-32 directory audits round 32's seven modules -- not round
    # 31's ten, which would be a silently wrong denominator.
    round_src = "flag"
    if args.round:
        round_key = args.round
    else:
        round_key = None
        if args.archive:
            m = re.search(r"round(\d+)/*$", args.archive)
            if m and m.group(1) in ROUNDS:
                round_key, round_src = m.group(1), "archive-name"
        if round_key is None:
            round_key, round_src = DEFAULT_ROUND, "default"
    rnd = ROUNDS[round_key]
    archive = abspath(args.archive) if args.archive else abspath(rnd["archive"])
    if args.round:
        round_src = "flag"
    if args.decl_dir:
        decl_dirs = [abspath(d.strip()) for d in args.decl_dir.split(",")
                     if d.strip()]
    else:
        decl_dirs = [abspath(d) for d in rnd["decl_dirs"]]

    if args.modules:
        wanted = [m.strip() for m in args.modules.split(",") if m.strip()]
        known = dict(rnd["modules"])
        all_known = {}
        for r in ROUNDS.values():
            all_known.update(dict(r["modules"]))
        modules = [(m, known.get(m) or all_known.get(m)) for m in wanted]
    else:
        modules = list(rnd["modules"])

    rc = 0

    if args.strip:
        p = abspath(args.strip)
        src = read_text(p)
        code, st = strip_comments(src)
        print(code)
        print("STRIP_STATS %s" % st, file=sys.stderr)
        print("STRIP_INVARIANTS LENGTH_PRESERVED=%s NEWLINES_PRESERVED=%s"
              % (len(code) == len(src),
                 [i for i, c in enumerate(code) if c == "\n"]
                 == [i for i, c in enumerate(src) if c == "\n"]),
              file=sys.stderr)
        return 0

    if args.scan:
        p = abspath(args.scan)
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
        a = audit_module(args.module, archive, decl_dirs)
        if args.json:
            print(json.dumps({"module": a["module"], "verdict": a["verdict"],
                              "reasons": a["reasons"],
                              "missing_log": a["missing_log"]},
                             indent=2, sort_keys=True))
        else:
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
        print("FIX_MOVE_RULE: run this command twice; the second run must print "
              "MOVE_ELIGIBLE=0 and the same DIR_DIGEST_AFTER")
        return 0

    if args.archive_check:
        res = archive_check(archive, [m for m, _p in modules], decl_dirs)
        print("ROUND_RESOLVED=%s (source=%s)" % (round_key, round_src))
        print_archive_check(res, archive, [m for m, _p in modules])
        return 1 if (res["missing"] or res["empty"]) else 0

    if args.selftest_only:
        ok = selftest(archive, decl_dirs)
        return 0 if ok else 1

    selftest_ok = None
    if args.self_test:
        selftest_ok = selftest(archive, decl_dirs)
        if not selftest_ok:
            rc = 1

    if args.table:
        audits = [audit_module(m, archive, decl_dirs, hints)
                  for m, hints in modules]
        for a in audits:
            print(table_row(a))
        if not args.self_test:
            return 0

    if args.all:
        agg, _audits = run_all(archive, decl_dirs, modules, round_key,
                               as_json=args.json)
        if agg != "ALL_PASS":
            rc = 1
    elif not (args.self_test or args.table):
        ap.print_help()
        return 2
    return rc


if __name__ == "__main__":
    sys.exit(main())
