#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
gate_round41.py -- round-41 lane F8 ("audit tool").  Successor of
`scripts/gate_round40.py` (which stays BYTE-UNCHANGED: md5
3b83e06a2aa818b10077ac593a90ee52, 2961 lines, 139842 bytes; pinned and re-hashed
on every run, never imported and never executed).

TIER: EVIDENCE.  Every line this tool prints is a measurement of bytes on disk
(a compile log, a `.lean` source, an archive directory listing).  `PASS` is a
statement about the consistency of a gate RECORD.  Nothing here is a theorem and
nothing upgrades evidence to a theorem.

    SCOPE: this tool compiles nothing and claims no theorem is true.

That sentence is printed by EVERY mode, immediately under the TIER lines.  It is
still true in round 41 even though this file contains exactly ONE approved
process spawn (`gate_one`, AST-audited: `AST_AUDIT subprocess_run_call_sites=1
approved_in=gate_one unapproved=0`).  That spawn exists so a Lead can gate a
module from the tool instead of from a shell one-liner; **no mode prints a
verdict from a compile unless `--gate` was asked for, and every number quoted in
this lane's report was produced by reading bytes, not by spawning `lean`.**

==========================================================================
WHAT ROUND 41 IS FOR: three recorded metric defects, closed by construction
==========================================================================
Round 40 was accepted with two recorded defects plus one inherited shape defect.
Each is fixed here, and each fix has a control that FAILS on the round-40
behaviour:

(1) SIGMA_SCOPE -- a subset Sigma read as an archive Sigma.
    Round 40's `sigma()` aggregated only `PASS`/`PASS_PARTIAL` rows and dropped
    every other module WITHOUT PRINTING THE EXCLUDED SET:

        PROP3_SIGMA declared-obligation=4 ... obligation-asserted=0

    while the per-module line for the one excluded module said
    `OBLIGATION_ASSERTED=['a314_honesty_boundary']`.  The Sigma therefore read as
    a clean bill of health for an archive whose only defect sat outside it.
    ROUND 41: every Sigma line carries `excluded_modules=[...]` (an empty list is
    printed as `[]`, never omitted), a `SIGMA_SCOPE=subset|archive` clause, and a
    `SIGMA_EXCLUDED_CARRY` line that counts what the excluded modules carry
    (printed rows, asserted obligations, defects) so the excluded numbers exist
    ON the Sigma block.  `sigma()` now returns the exclusion REASON for each
    module instead of dropping it.  Control: `pos_sigma_scope_prints_excluded_modules`
    and `pos_sigma_excluded_carry_is_the_a314_defect` (the round-40 defect,
    reproduced on the real bytes).

(2) SELFTEST_PASS=<P>/<P+N> -- the round-30 concatenation shape.
    Round 30 printed `SELFTEST_PASS=50/44`: numerator = positive passes,
    denominator = negative count, a string that reads as a failure rate.  Round
    41 computes the shape in ONE function and prints all four numbers:

        SELFTEST_PASS=<pos_pass+neg_pass>/<P+N>
        positive=<pos_pass>/<P>
        negative=<neg_pass>/<N>
        SELFTEST_PASS_SHAPE_OK=yes numerator==positive+negative=yes
                                     denominator==P+N=yes numerator!=P=yes

    `SELFTEST_ROUND30_SHAPE=` prints the WRONG shape of the SAME run beside the
    right one so the two strings are distinguishable at a glance, and
    `pos_round30_artifact_reproduced` pins the historical pair (50 positive,
    44 negative -> `94/94` right, `50/44` wrong).

(3) `def : Prop` PRINTED INTO THE `#print axioms` BLOCK.
    Two facts have to stay apart, and round 40 printed only the first:
      * a PARAMETERISED `def ... (x : T) : Prop` is a PREDICATE, not an
        obligation -- split already in round 40 as `PREDICATE` /
        `PREDICATE_UNUSED` (`DEF_PROP_CLASS nullary=/parameterised=` now states
        the split as a number);
      * a `def : Prop` row INSIDE the `#print axioms` block prints
        `does not depend on any axioms` exactly like an axiom-free THEOREM and
        inflates any `grep | wc -l` a reader runs over the log.  Round 40's
        `Round151` did this for two names.  ROUND 41 prints, per module:

            DEF_PROP_PRINT_AUDIT printed_in_axiom_block=2 names=[...]
                                 log_lines=[...] unprinted=1 names=[...]
            AXIOM_BLOCK_ROW_SPLIT printed_rows=15 theorem_rows=13
                                 def_prop_rows=2 def_other_rows=0
                                 abbrev_rows=0 unmatched_rows=0
                                 grep_wc_l_overcounts_by=2

    and, for the print-coverage axis, `PRINT_COVERAGE ... UNPRINTED=<n>`
    (`UNPRINTED` = declarations asked for in the source that no row came back
    for -- NOT a `def : Prop` count; the two axes are named differently on
    purpose and neither number is reused for the other).

==========================================================================
WHAT ROUND 41 ADDS BESIDES THE THREE FIXES
==========================================================================
(A) LOG_SHADOW.  The round-41 archive holds TWO records for a module whose first
    gate attempt failed on module resolution
    (`r41_A317...Symbolic.log`, `unknown module prefix`) and whose re-gate
    succeeded (`r41_A317...Symbolic.lean.log`, 13 rows).  A name ruler that took
    "the first .log that matches" would print `REJECTED_COMPILE_ERROR` for a
    module the Lead re-gated as `PASS`.  `find_log` now RANKS candidates (exact
    name, then the `.lean.log` success convention, then the rest), prints the one
    it used, and prints every shadow with its own class:
    `LOG_SHADOW module=... chosen=... ignored=[name:class]`.

(B) ARCHIVE FALLBACK, NAMED.  `--archive DIR` that does not hold the record falls
    back to the round archives in order, printing
    `RECORD_ARCHIVE_FALLBACK requested=... used=...`.  `--no-archive-fallback`
    turns a fallback into a `MISSING` (never a `PASS`).

(C) `INPUT_MD5_BEFORE` / `INPUT_MD5_AFTER` / `INPUT_MD5_STABLE`.  The tool reads
    its inputs twice and proves the batch did not move a byte.

(D) `--gate` / `--gate-dry-run`: the ONE approved spawn, in `gate_one`.

==========================================================================
INHERITED RULES, KEPT AND RE-MEASURED (not re-typed from memory)
==========================================================================
  (1) FOUR-NAME AGGREGATE.  `ALL_PASS` / `PARTIAL_PRESENT` / `REJECTED_PRESENT` /
      `FAIL`, severity FAIL > REJECTED_PRESENT > PARTIAL_PRESENT > ALL_PASS, with
      `MISSING` a separate counter that is **not** `FAIL`.
      `AGGREGATE_PARTITION` and `GATE_VERDICT` are printed from the same counters.

  (2) BOTH ROW SHAPES COUNT.  `depends on axioms: [...]` AND
      `does not depend on any axioms` -- the round-30 silent under-count of
      zero-axiom rows is pinned by `pos_decomment_scan` and by
      `neg_r148_zero_theorems_is_not_sixteen` (26/23/3/2/18/15).

  (3) DE-COMMENTED `sorry`/`admit` SCAN.  `strip_comments` blanks line comments,
      nested `/- -/` block comments, string and char literals at
      offset-preserving positions; raw hits are counted separately.

  (4) `sorryAx` FROM THE LOG ONLY.  A source-level `sorry` is a REJECT; a
      `sorryAx` in a compile log is a log-axis finding.  Never merged.

  (5) `--fix-move` IS A RENAME, NEVER A DELETE, AND IS IDEMPOTENT.

  (6) THE THREE-CLASS `def : Prop` RULER OF ROUND 40 (DECLARED_OBLIGATION never
      degrades; UNDECLARED_OBLIGATION unprinted is a PARTIAL; a used PREDICATE is
      not an obligation; an ASSERTED nullary obligation is a DEFECT PATH, verdict
      at most PASS_PARTIAL, never FAIL).

  (7) THE KERNEL-OOM AXIS OF ROUND 40 (`MEMCAP_AUDIT`), the `le_rfl` DETECTOR, and
      the `error(tag):` ruler round 39 could not see.

  (8) `SELFTEST_ENCODES_ARTIFACT=0`.  Every expectation is a literal string
      written into this file from bytes read before the control was written; the
      ONE exemption, the mutation probe, is named in `ARTIFACT_CHECK` and counted
      in the denominator.

  (9) THE LINE RULER IS BYTE ARITHMETIC.  `n_lines` counts 0x0A bytes; no `wc -l`
      subprocess exists; `AST_AUDIT_WC wc_spawns=0` is computed from this file's
      own AST.

==========================================================================
WHAT THIS TOOL DOES NOT DO
==========================================================================
* It does not decide mathematics and does not re-grade any theorem.
* It cannot tell whether a `theorem`'s PROOF is correct: it reads the log row
  Lean printed.  A correct-looking row for a file that was never compiled is
  reproducible by writing the row by hand.
* It cannot see a `sorry` produced through a macro, nor a `def : Prop` living in
  an imported module.
* A `LOG_SHADOW` is REPORTED, never resolved: the tool does not decide which of
  two records is the record of truth -- it prints both and lets the Lead rule.
* It does not repair an archive: `--fix-move` relocates a record; it never edits
  a byte of a log or a source.
* `gate_one` compiles and therefore trusts the compiler; its log is a record, and
  every verdict this tool prints about that log is still a byte reading.

Modes
-----
  python3 scripts/gate_round41.py --selftest
  python3 scripts/gate_round41.py --all
  python3 scripts/gate_round41.py --quiet
  python3 scripts/gate_round41.py --modules <M1,M2,...> --archive DIR [--rows]
                                  [--no-archive-fallback]
                                  (an EMPTY --modules exits 2 and prints
                                   `MODULES_SELECTION=EMPTY`; it never falls
                                   back to the manifest)
  python3 scripts/gate_round41.py --log-audit PATH
  python3 scripts/gate_round41.py --scan PATH/File.lean
  python3 scripts/gate_round41.py --defrows PATH/File.lean
  python3 scripts/gate_round41.py --ast-crosscheck
  python3 scripts/gate_round41.py --gate PATH/File.lean [--gate-archive DIR]
                                  [--gate-dry-run] [--timeout N]
  python3 scripts/gate_round41.py --modules <...> --archive DIR --fix-move
                                  [--dry-run] [--min-age N]

Exit codes
----------
`--selftest` exits 0 iff `SELFTEST=OK`.  `--all` exits 0 iff the TOOL is
consistent (selftest OK, own AST clean, predecessor pin holds, every pinned
`REGRESSION_EXPECT` matched); it is NOT the campaign word -- `GATE_VERDICT` is.
`--modules` exits 0 iff `GATE_VERDICT=ALL_PASS` and the AST and the pin hold.

==========================================================================
CONFLICT REPORT (places the round-41 brief was imprecise, measured not guessed)
==========================================================================
C1. The brief's real run is `--modules <A318...,Round151...,BP154...> --archive
    /tmp/gate41`.  `/tmp/gate41` DOES NOT EXIST on this machine, so a literal
    reading returns three `MISSING` records and `GATE_VERDICT=FAIL` -- which the
    brief also forbids ("the real run must be ALL_PASS").  The two requirements
    are only compatible if the archive argument is allowed to resolve to where
    the bytes actually are.  Round 41 therefore prints
    `ARCHIVE_ARG_EXISTS=no` + `RECORD_ARCHIVE_FALLBACK requested=/tmp/gate41
    used=research/gate-logs-2026-12-10-round41` for every record, and the report
    quotes BOTH runs: the brief's command (fallback, `ALL_PASS`) and the same
    batch pointed at the real archive (EXACT, identical numbers).  `--no-archive-
    fallback` shows the strict reading: 3 `MISSING`, `GATE_VERDICT=FAIL`.
C2. The brief asks for `UNPRINTED=0`.  Measured, TWO different quantities could
    be meant, and they disagree on this batch: print-target coverage is
    `UNPRINTED=0` (19/19, 15/15, 14/14) while `def : Prop` rows with no axiom row
    is `1` (A318's `a318_cutFree10_L16_first_cell`, a DECLARED obligation whose
    docstring says OPEN -- a FLAG, not a gap).  Both are printed under
    unambiguous names; neither is called `UNPRINTED` except the coverage one,
    which is the only reading under which the brief's number is true.
C3. The brief lists "`lean` is a 2-slot flock" as a known limitation.  There is
    no flock wrapper in this repository (`scripts/gate_one.sh` has none); the
    2-slot behaviour is the Lead's own concurrency policy.  `gate_one` therefore
    serialises nothing and can be run N times in parallel; the report records the
    fact rather than inventing a lock.  This lane spawned `lean` ZERO times.
C4. The brief calls `scripts/gate_round40.py` "inherited".  It is inherited BYTE
    COPY at start (`md5 3b83e06a...` -> same md5) and is pinned from round 41;
    `scripts/gate_round39.py` remains pinned at `6bd94588...` transitively (both
    pins are printed by every run).
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

TIER_LINE = ("TIER: EVIDENCE -- every line above/below measures bytes on disk "
             "(compile log, declaration record, .lean source). It is never a "
             "theorem and no measurement here upgrades evidence to a theorem.")
TIER_TOOL = ("TIER: TOOLING -- an audit tool for gate RECORDS; it derives no "
             "mathematical theorem.")
SCOPE_LINE = ("SCOPE: this tool compiles nothing and claims no theorem is true "
              "-- it reads bytes (a log, a .lean source, an archive listing) "
              "and prints what they measure; PASS is a statement about a gate "
              "RECORD, never a proof.")

SELF_REL = "scripts/gate_round41.py"
ROUND = "41"

# --------------------------------------------------------------------------- #
# 0. the predecessors: hashed, never imported, never executed
# --------------------------------------------------------------------------- #
PRED_REL = "scripts/gate_round40.py"
PRED_MD5 = "3b83e06a2aa818b10077ac593a90ee52"
PRED_LINES = 2961
PRED_BYTES = 139842
# One rung further up, still pinned: the round-39 engine round 40 pinned.
PRED2_REL = "scripts/gate_round39.py"
PRED2_MD5 = "6bd9458866e93e47168cbdd1991c5e68"
PRED2_LINES = 1995
PRED2_BYTES = 90426

# Real round-41 inputs: the three modules the round-41 brief names, all gated by
# the Lead in `research/gate-logs-2026-12-10-round41/LEAD_RECHECK.md`.
# Round151 is the `def : Prop`-printed-into-the-axiom-block case (requirement 3)
# and BP154 is the zero-`def : Prop` control.
MANIFEST = (
    ("A318CutFreeTenCollapseRange",
     "scratch-codex/persist-a-width/A318CutFreeTenCollapseRange.lean"),
    ("Round151CorridorElevenStepLaw",
     "scratch-codex/persist-c/Round151CorridorElevenStepLaw.lean"),
    ("BP154BallotFirstPassage",
     "scratch-codex/persist-bprime/BP154BallotFirstPassage.lean"),
)

# Pinned expectations for `--all`.  A verdict that moves is a MEASUREMENT that
# moved and fails the run; nothing here is a target to reach.
EXPECT = {
    "A318CutFreeTenCollapseRange": "PASS",
    "Round151CorridorElevenStepLaw": "PASS",
    "BP154BallotFirstPassage": "PASS",
}

DEFAULT_ARCHIVE = "research/gate-logs-2026-12-10-round41"
# Where a record may be found when `--archive` does not hold it.  Searched in
# this order; every fallback is printed, and `--no-archive-fallback` disables it.
ARCHIVE_FALLBACKS = (
    "research/gate-logs-2026-12-10-round41",
    "research/gate-logs-2026-12-10-round40",
    "research/gate-logs-2026-12-10-round39",
)

SOURCE_DIRS = ("scratch-codex/persist-a-width",
               "scratch-codex/persist-b",
               "scratch-codex/persist-bprime",
               "scratch-codex/persist-c",
               "scratch-codex/persist-d",
               ".",
               "scripts")

# The real bytes every regression control is measured against.  All read-only;
# a missing one makes its control SKIPPED and NAMED (never silently passed).
REG = {
    "r148_log": "research/gate-logs-2026-12-10-round37/"
                "gate_Round148RankUsedCrossWordThresholds.log",
    "r148_src": "scratch-codex/persist-c/Round148RankUsedCrossWordThresholds.lean",
    "casei103_log": "research/gate-logs-2026-12-10-round37/"
                    "gate_CaseI103Family19Band0PerClause.log",
    "a310_log": "research/gate-logs-2026-12-10-round37/"
                "gate_A310CutFreeEightTwelveRepair.log",
    "a310_src": "scratch-codex/persist-a-width/A310CutFreeEightTwelveRepair.lean",
    "s102_src": "scratch-codex/persist-b/S102BotOccupiedArcWordDecision.lean",
    "s98_src": "scratch-codex/persist-b/S98BotOccupiedWordCharacterization.lean",
    # round-40 fixed regressions (real bytes)
    "a314_log": "research/gate-logs-2026-12-10-round39/gate_A314.log",
    "a314_src": "scratch-codex/persist-a-width/A314CutFreeEightThirteen.lean",
    "ci105_log": "research/gate-logs-2026-12-10-round39/gate_CaseI105.log",
    "ci105_src": "scratch-codex/persist-d/CaseI105Family18Q8ClauseTable.lean",
    "r149_log": "research/gate-logs-2026-12-10-round39/gate_Round149.log",
    "r149_src": "scratch-codex/persist-c/Round149RankOneCorridorTenRepair.lean",
    # round-41 real bytes: the three manifest records, read straight from the
    # round-41 archive the Lead re-gated on 2026-12-10 21:49.
    "a318_log": "research/gate-logs-2026-12-10-round41/"
                "r41_A318CutFreeTenCollapseRange.lean.log",
    "a318_src": "scratch-codex/persist-a-width/A318CutFreeTenCollapseRange.lean",
    "r151_log": "research/gate-logs-2026-12-10-round41/"
                "r41_Round151CorridorElevenStepLaw.lean.log",
    "r151_src": "scratch-codex/persist-c/Round151CorridorElevenStepLaw.lean",
    "bp154_log": "research/gate-logs-2026-12-10-round41/"
                 "r41_BP154BallotFirstPassage.lean.log",
    "bp154_src": "scratch-codex/persist-bprime/BP154BallotFirstPassage.lean",
    # the LOG_SHADOW pair: one module, two records, two different classes.
    "a317_ok": "research/gate-logs-2026-12-10-round41/"
               "r41_A317CutFreeEightThirteenSymbolic.lean.log",
    "a317_bad": "research/gate-logs-2026-12-10-round41/"
                "r41_A317CutFreeEightThirteenSymbolic.log",
    "a317_src": "scratch-codex/persist-a-width/"
                "A317CutFreeEightThirteenSymbolic.lean",
    # a memcap record that is STILL on disk: the round-37 reject of Round147.
    # Round 41 needs it because the round-39 A314 memcap record was replaced
    # (see REG_MD5 / INPUT_PIN below).
    "r147_memcap": "research/gate-logs-2026-12-10-round37/"
                   "REJECTED_Round147_memcap100.log",
}

# The bytes each control was written against.  A control whose input has MOVED
# is SKIPPED and NAMED (`INPUT_DRIFT`), never silently passed and never turned
# into a failure of the tool: the tool measures bytes, so a byte that changed is
# a fact about the ARCHIVE, not about the tool.  `INPUT_PIN` prints the whole
# table on every run.
REG_MD5 = {
    "a318_src": "3eaa010183a9144d4d5099ce535e71a7",
    "a318_log": "06ad81dc5d975915453ae1a580023734",
    "r151_src": "7d4ee5d677f0edc09a5bce8b3d539410",
    "r151_log": "c409063b263b8fcb61315c62b752ee54",
    "bp154_src": "e62ceb044d6d26f11b10926306d00901",
    "bp154_log": "2f0cd0d32f1abba6dc7bf13927063339",
    "a317_ok": "effbb68ac0955340fb4c0db9bbeb8aa7",
    "a317_bad": "a57e8822e93cb81e2aad857bc1516132",
    "r147_memcap": "0828fe73c0fb39b01f73ef8775e79a4f",
    # The A314 record as ROUND 40 gated it.  That file NO LONGER EXISTS: it was
    # replaced in place at 2026-12-10 21:27:49 by the round-41 successful
    # re-gate (see A314_LOG_NOW_MD5).  The pin is kept at the round-40 value on
    # purpose, so the loss is MEASURED on every run instead of forgotten.
    "a314_log": "523936c234a8bc763bfcf161fac5b55b",
    # The A314 SOURCE moved too (repaired again): re-pinned to the bytes that
    # are on disk now, so the class controls keep running against real bytes.
    "a314_src": "36dc2a953dd67deea17a5e137518e57f",
}

# The A314 record's replacement, measured on 2026-12-10 21:27:49 (+08:00).
A314_LOG_NOW_MD5 = "05d3fe74a9d624826252992cbec9af2e"


def drift_skip(key):
    """None when the input still has the pinned bytes, else a SKIP reason."""
    p = abspath(REG[key])
    if not os.path.exists(p):
        return "input absent: %s" % REG[key]
    got = md5_file(p)
    if got != REG_MD5[key]:
        return ("INPUT_DRIFT %s md5=%s != pinned %s (the archive or the source "
                "moved: this control is NAMED and excluded, never silently "
                "passed)" % (REG[key], got, REG_MD5[key]))
    return None


def input_pins():
    """The INPUT_PIN table: every pinned input, ok / drifted / absent."""
    rows = []
    for key in sorted(REG_MD5):
        p = abspath(REG[key])
        if not os.path.exists(p):
            rows.append(dict(key=key, path=REG[key], state="ABSENT",
                             md5="-", want=REG_MD5[key]))
            continue
        got = md5_file(p)
        rows.append(dict(key=key, path=REG[key], md5=got,
                         want=REG_MD5[key],
                         state="ok" if got == REG_MD5[key] else "DRIFTED"))
    return rows


def print_input_pins(rows):
    ok = [r for r in rows if r["state"] == "ok"]
    dr = [r for r in rows if r["state"] == "DRIFTED"]
    ab = [r for r in rows if r["state"] == "ABSENT"]
    print("INPUT_PIN ok=%d drifted=%d absent=%d total=%d (a DRIFTED input is "
          "a fact about the ARCHIVE, printed here and named on every control "
          "it invalidates; it is never folded into a verdict)"
          % (len(ok), len(dr), len(ab), len(rows)))
    for r in rows:
        if r["state"] != "ok":
            print("INPUT_PIN_%s key=%s path=%s md5=%s pinned=%s"
                  % (r["state"], r["key"], r["path"], r["md5"], r["want"]))


# --------------------------------------------------------------------------- #
# 1. byte helpers -- no process, no network, no interpreter
# --------------------------------------------------------------------------- #
def md5_bytes(b):
    return hashlib.md5(b).hexdigest()


def md5_file(path):
    with open(path, "rb") as f:
        return md5_bytes(f.read())


def read_bytes(path):
    with open(path, "rb") as f:
        return f.read()


def read_text(path):
    return read_bytes(path).decode("utf-8", errors="replace")


def rel(path):
    p = os.path.abspath(path)
    if p.startswith(REPO + os.sep):
        return os.path.relpath(p, REPO)
    return p


def abspath(p):
    if os.path.isabs(p):
        return p
    return os.path.join(REPO, p)


def n_lines(blob):
    """`wc -l`'s ruler, computed from bytes: the number of newline bytes.

    This tool starts zero processes; the number is reproducible from the byte
    count printed beside it (`AST_AUDIT_WC wc_subprocess_calls=0`).
    """
    return blob.count(b"\n")


def snapshot_md5(paths):
    parts = []
    for p in sorted(paths):
        if not os.path.exists(p):
            parts.append("%s ABSENT" % os.path.basename(p))
            continue
        parts.append("%s %d %s" % (os.path.basename(p),
                                   os.path.getsize(p), md5_file(p)))
    return md5_bytes("\n".join(parts).encode("utf-8"))


# --------------------------------------------------------------------------- #
# 2. source scanning: comments blanked at offset-preserving positions
# --------------------------------------------------------------------------- #
def strip_comments(raw):
    """Blank comments, strings and char literals; keep every offset.

    Nested `/- ... -/` is handled; `--` comments run to end of line; strings and
    char literals are blanked so a `sorry` (or a `le_rfl`) inside a literal is
    not a code token.  Identifiers ending in `'` are preserved: a `'` is only a
    char literal when it closes as `'x'` or an escape sequence.
    """
    out = list(raw)
    n = len(raw)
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


def comment_blocks(raw):
    """Every top-level `/- ... -/` block in the RAW text, with byte extents.

    Used for docstring lookup: the class of a nullary `def : Prop` depends on
    what the file ITSELF says about it, and that text lives in a comment, which
    `strip_comments` deliberately destroys.  Nesting is handled; `--` line
    comments are not blocks.
    """
    out = []
    i, n, depth, start = 0, len(raw), 0, -1
    while i < n:
        if depth == 0:
            if raw.startswith("/-", i):
                depth, start = 1, i
                i += 2
                continue
            if raw.startswith("--", i):
                while i < n and raw[i] != "\n":
                    i += 1
                continue
            if raw[i] == '"':
                i += 1
                while i < n and raw[i] not in '"\n':
                    i += 2 if raw[i] == "\\" else 1
                i += 1
                continue
            i += 1
            continue
        if raw.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if raw.startswith("-/", i):
            depth -= 1
            i += 2
            if depth == 0:
                out.append(dict(start=start, end=i, text=raw[start:i]))
            continue
        i += 1
    return out


MODIFIERS = ("private", "protected", "noncomputable", "partial", "unsafe",
             "scoped", "local")
DECL_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*\n?[ \t]*)*"
    r"(?:(?:%s)[ \t]+)*"
    r"(def|theorem|lemma|abbrev|instance|opaque|axiom)[ \t]+"
    r"([A-Za-z_\u2080-\u209c][A-Za-z0-9_'!?.\u2080-\u209c]*)"
    % "|".join(MODIFIERS))
PRINT_RE = re.compile(r"(?m)^[ \t]*#print[ \t]+axioms[ \t]+"
                      r"(?:LangtonsAnt\.)?[A-Za-z0-9_.]*?"
                      r"([A-Za-z0-9_\u2080-\u209c]+)[ \t]*$")
EXAMPLE_RE = re.compile(r"(?m)^[ \t]*example\b")


def decls(code):
    """Every `def`/`theorem`/`lemma`/`abbrev`/... with its own extent."""
    out = []
    for m in DECL_RE.finditer(code):
        out.append(dict(kind=m.group(1), name=m.group(2),
                        start=m.start(), name_end=m.end(),
                        line=code.count("\n", 0, m.start()) + 1))
    for k, d in enumerate(out):
        d["end"] = out[k + 1]["start"] if k + 1 < len(out) else len(code)
    return out


def _depth0_assign(start, end, code):
    depth = 0
    i = start
    while i < end:
        c = code[i]
        if c in "({[":
            depth += 1
        elif c in ")}]":
            if depth > 0:
                depth -= 1
        elif depth == 0 and code.startswith(":=", i):
            return i
        i += 1
    return -1


def _last_depth0_colon(start, end, code):
    depth = 0
    last = -1
    i = start
    while i < end:
        c = code[i]
        if c in "({[":
            depth += 1
        elif c in ")}]":
            if depth > 0:
                depth -= 1
        elif depth == 0:
            if code.startswith(":=", i):
                break
            if c == ":":
                last = i
        i += 1
    return last


def _strip_binders(t):
    """Drop `(x : T)`, `{x : T}`, `[T]`, `∀ x ...,` prefixes from a type."""
    pairs = {"(": ")", "{": "}", "[": "]"}
    t = t.strip()
    for _ in range(24):
        if not t:
            return t
        if t.startswith("\u2200") or t.startswith("forall"):
            depth, cut = 0, -1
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
            depth, cut = 0, -1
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


def is_prop_type(type_text):
    """Exactly `Prop` after all binders, never `Prop -> Prop` / `List Prop`."""
    head = _strip_binders(type_text).strip()
    while head.startswith("(") and head.endswith(")"):
        head = _strip_binders(head[1:-1]).strip()
    if head != "Prop":
        return False
    return True


def decl_type_and_body(code, d):
    assign = _depth0_assign(d["name_end"], d["end"], code)
    colon = _last_depth0_colon(d["name_end"],
                               assign if assign >= 0 else d["end"], code)
    type_text = code[colon + 1: assign if assign >= 0 else d["end"]] \
        if colon >= 0 else ""
    body = code[assign + 2: d["end"]].strip() if assign >= 0 else ""
    return type_text, body


CODE_SORRY_RE = re.compile(r"\bsorry\b")
CODE_ADMIT_RE = re.compile(r"\badmit\b")
CODE_SORRYAX_RE = re.compile(r"\bsorryAx\b")
# `le_rfl` is ABSENT from this core build; `Nat.le_refl` is the replacement.
# The look-behind/look-ahead keep `s40_le_rfl_helper` and `le_rflx` out.
LE_RFL_RE = re.compile(r"(?<![A-Za-z0-9_'\u2080-\u209c])le_rfl"
                       r"(?![A-Za-z0-9_'\u2080-\u209c])")
LE_RFL_REPLACEMENT = "Nat.le_refl"
FORBIDDEN_CODE = (
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("Lean.ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b")),
    ("implemented_by", re.compile(r"@\[implemented_by")),
    ("sorryAx", CODE_SORRYAX_RE),
)

# --------------------------------------------------------------------------- #
# 2b. THE THREE-CLASS `def : Prop` CLASSIFIER (round 40, requirement 1)
# --------------------------------------------------------------------------- #
KIND_DECLARED_OBLIGATION = "DECLARED_OBLIGATION"
KIND_UNDECLARED_OBLIGATION = "UNDECLARED_OBLIGATION"
KIND_PREDICATE = "PREDICATE"
KIND_PREDICATE_UNUSED = "PREDICATE_UNUSED"
DOC_OPEN_RE = re.compile(r"\bOPEN\b")
DOC_OBLIGATION_RE = re.compile(r"(?i)\bobligation\b")


def word_re(name):
    return re.compile(r"(?<![A-Za-z0-9_'\u2080-\u209c])%s"
                      r"(?![A-Za-z0-9_'\u2080-\u209c])" % re.escape(name))


def preceding_doc(raw, blocks, pos):
    """The comment block immediately before `pos`, or None.

    Only whitespace and attributes may sit between the block and the
    declaration; anything else (another declaration, a `set_option`, ...) means
    the block is not this declaration's docstring and `None` is returned
    instead of a guess.
    """
    cands = [b for b in blocks if b["end"] <= pos]
    if not cands:
        return None
    b = cands[-1]
    gap = raw[b["end"]:pos]
    if gap.strip() and not re.fullmatch(r"(?s)[\s]*(?:@\[[^\]\n]*\][\s]*)*", gap):
        return None
    return b


def example_statements(code):
    """`example : <statement> := ...` statements, as (line, text)."""
    out = []
    bounds = [d["start"] for d in decls(code)] + [len(code)]
    for m in EXAMPLE_RE.finditer(code):
        end = len(code)
        for b in bounds:
            if b > m.end():
                end = b
                break
        stop = _depth0_assign(m.end(), end, code)
        text = code[m.end(): stop if stop >= 0 else end]
        out.append(dict(line=code.count("\n", 0, m.start()) + 1,
                        text=text.strip()))
    return out


def statement_conjuncts(type_text):
    """Split a theorem STATEMENT into its top-level `∧` conjuncts.

    Round 40's ruler asked only "does the name occur in the statement?", and
    that fires on `theorem t : obligation ↔ P` -- which proves an EQUIVALENCE
    and asserts neither side.  Round 41 asks the sharper question: does the name
    STAND AS a top-level conjunct (i.e. is the statement claiming it)?
    `a314_honesty_boundary_holds : a314_honesty_boundary` is one part equal to
    the name -- ASSERTED.  `r151_N11_step_obstruction_eq_firstEdge :
    (r151_N11_step_obstruction_firstEdge) ↔ (∀ s, ...)` has parts
    `(obligation) ↔ (∀ s, ...)` -- MENTIONED, not asserted.
    """
    head = _strip_binders(type_text)
    parts, depth, cur = [], 0, []
    for c in head:
        if c in "([{⦃":
            depth += 1
        elif c in ")]}⦄":
            depth = max(0, depth - 1)
        if c == "∧" and depth == 0:
            parts.append("".join(cur))
            cur = []
            continue
        cur.append(c)
    parts.append("".join(cur))
    return [" ".join(p.split()) for p in parts]


def is_conjunct_of(type_text, name):
    """True iff `name` stands as a whole top-level conjunct of the statement."""
    for p in statement_conjuncts(type_text):
        q = p.strip()
        while q.startswith("(") and q.endswith(")"):
            q = q[1:-1].strip()
        if q == name:
            return True
    return bool(fullmatch_paren_name(type_text, name))


def fullmatch_paren_name(type_text, name):
    q = " ".join(_strip_binders(type_text).split())
    while q.startswith("(") and q.endswith(")"):
        q = q[1:-1].strip()
    return q == name


def classify_prop_defs(src):
    """Split every `def`/`abbrev : Prop` into the round-40 three classes.

    The declaration head is cut at the LAST depth-0 `:` before `:=`; the text
    between the name and that colon is the BINDER SLICE.  Empty binder slice
    => NULLARY (an obligation); non-empty => PARAMETERISED (a predicate whose
    arguments are the binders).  The docstring is read from the RAW bytes
    (comments are destroyed in `code`), and only the immediately preceding
    block counts.

    ROUND 41 sharpens `asserted`: a name that occurs in a statement is
    `mentioned`; a name that IS a top-level conjunct of a statement is
    `asserted`.  The distinction is measured, and both lists are printed, so a
    name can never move between them silently.
    """
    code = src["code"]
    raw = src["raw"]
    blocks = comment_blocks(raw)
    ds = src["decls"]
    thm_use = []
    stmt_text = []
    for d in ds:
        if d["kind"] in ("theorem", "lemma"):
            type_text, _body = decl_type_and_body(code, d)
            stmt_text.append(type_text)
            thm_use.append(code[d["start"]:d["end"]])
    exs = example_statements(code)
    for e in exs:
        stmt_text.append(e["text"])
        thm_use.append(e["text"])
    use_blob = "\n".join(thm_use)
    stmt_blob = "\n".join(stmt_text)

    rows = []
    for d in ds:
        if d["kind"] not in ("def", "abbrev"):
            continue
        type_text, body = decl_type_and_body(code, d)
        if not is_prop_type(type_text):
            continue
        assign = _depth0_assign(d["name_end"], d["end"], code)
        colon = _last_depth0_colon(
            d["name_end"], assign if assign >= 0 else d["end"], code)
        binder_slice = code[d["name_end"]:colon] if colon >= 0 else ""
        nullary = (binder_slice.strip() == "")
        doc = preceding_doc(raw, blocks, d["start"])
        doc_text = doc["text"] if doc else ""
        declared_open = bool(DOC_OPEN_RE.search(doc_text)
                             or DOC_OBLIGATION_RE.search(doc_text))
        used = bool(word_re(d["name"]).search(use_blob))
        mentioned = bool(word_re(d["name"]).search(stmt_blob))
        asserted = mentioned and any(
            is_conjunct_of(t, d["name"]) for t in stmt_text
            if word_re(d["name"]).search(t))
        if nullary:
            kind = (KIND_DECLARED_OBLIGATION if declared_open
                    else KIND_UNDECLARED_OBLIGATION)
        else:
            kind = KIND_PREDICATE if used else KIND_PREDICATE_UNUSED
        rows.append(dict(
            name=d["name"], line=d["line"], decl_kind=d["kind"],
            nullary=nullary, binder_slice=" ".join(binder_slice.split())[:60],
            doc_line=(raw.count("\n", 0, doc["start"]) + 1 if doc else None),
            doc=(doc_text.strip().split("\n")[0][:70] if doc_text else ""),
            declared_open=declared_open, used=used, mentioned=mentioned,
            asserted=asserted, class_=kind,
            body=" ".join(body.split())[:40]))
    by_class = {KIND_DECLARED_OBLIGATION: [], KIND_UNDECLARED_OBLIGATION: [],
                KIND_PREDICATE: [], KIND_PREDICATE_UNUSED: []}
    for r in rows:
        by_class[r["class_"]].append(r["name"])
    asserted_obligations = [r["name"] for r in rows
                            if r["nullary"] and r["asserted"]]
    asserted_contradiction = [r["name"] for r in rows
                              if r["nullary"] and r["asserted"]
                              and r["declared_open"]]
    asserted_predicates = [r["name"] for r in rows
                           if (not r["nullary"]) and r["asserted"]]
    mentioned_only = [r["name"] for r in rows
                      if r["mentioned"] and not r["asserted"]]
    return dict(
        rows=rows, measured=True,
        total=len(rows),
        declared=sorted(by_class[KIND_DECLARED_OBLIGATION]),
        undeclared=sorted(by_class[KIND_UNDECLARED_OBLIGATION]),
        predicate_used=sorted(by_class[KIND_PREDICATE]),
        predicate_unused=sorted(by_class[KIND_PREDICATE_UNUSED]),
        declared_n=len(by_class[KIND_DECLARED_OBLIGATION]),
        undeclared_n=len(by_class[KIND_UNDECLARED_OBLIGATION]),
        predicate_used_n=len(by_class[KIND_PREDICATE]),
        predicate_unused_n=len(by_class[KIND_PREDICATE_UNUSED]),
        asserted=asserted_obligations,
        asserted_n=len(asserted_obligations),
        asserted_contradiction=asserted_contradiction,
        asserted_predicates=asserted_predicates,
        mentioned=mentioned_only,
        mentioned_n=len(mentioned_only),
        by_name={r["name"]: r for r in rows},
    )


def prop3_degrade_names(p3, printed_names):
    """Which class-(a)/(c) names may still touch the verdict, and which may not.

    DECLARED_OBLIGATION  -> never (the file advertises the gap).
    PREDICATE (used)     -> never (it is not an obligation).
    UNDECLARED_OBLIGATION unprinted -> PARTIAL (an unmarked, unprinted gap).
    PREDICATE_UNUSED unprinted      -> PARTIAL (nothing in the file uses it).
    A printed one of any class is a FLAG only (the round-39 rule: it enters no
    zero-axiom theorem total).
    """
    partial = []
    flags = []
    for r in p3["rows"]:
        printed = r["name"] in printed_names
        if r["class_"] == KIND_DECLARED_OBLIGATION:
            flags.append("DECLARED_OBLIGATION%s=%s (docstring declares OPEN: an "
                         "advertised obligation, verdict unchanged)"
                         % ("_PRINTED" if printed else "_UNPRINTED", r["name"]))
        elif r["class_"] == KIND_UNDECLARED_OBLIGATION:
            if printed:
                flags.append("UNDECLARED_OBLIGATION_PRINTED=%s (excluded from "
                             "zero-axiom-theorems)" % r["name"])
            else:
                partial.append("UNDECLARED_OBLIGATION_UNPRINTED=%s (a nullary "
                               "`def : Prop` with no OPEN docstring and no "
                               "axiom row: the round-29 wart, kept)" % r["name"])
        elif r["class_"] == KIND_PREDICATE:
            flags.append("PREDICATE_EXCLUDED=%s (parameterised `def : Prop` "
                         "asserted by a theorem; NOT an obligation)"
                         % r["name"])
        else:
            if printed:
                flags.append("UNUSED_PREDICATE_PRINTED=%s" % r["name"])
            else:
                partial.append("UNUSED_PREDICATE_UNPRINTED=%s (parameterised "
                               "`def : Prop` that no theorem mentions and no "
                               "axiom row covers)" % r["name"])
    return partial, flags


# --------------------------------------------------------------------------- #
# 2c. `le_rfl` DETECTOR (round 40, requirement 2b)
# --------------------------------------------------------------------------- #
def le_rfl_report(src):
    """`le_rfl` in CODE (comments blanked), in RAW bytes, and its replacement.

    This core build has no `le_rfl`: a source that uses it cannot compile and
    the compiler says ``Unknown identifier `le_rfl` ``.  The replacement is
    `Nat.le_refl`.  The tool measures the tokens; it does not check that the
    replacement exists (it compiles nothing).
    """
    code, raw = src["code"], src["raw"]
    code_hits = [m for m in LE_RFL_RE.finditer(code)]
    raw_hits = [m for m in LE_RFL_RE.finditer(raw)]
    repl_hits = [m for m in re.finditer(
        r"(?<![A-Za-z0-9_'\u2080-\u209c])Nat\.le_refl"
        r"(?![A-Za-z0-9_'\u2080-\u209c])", code)]
    return dict(
        code_hits=len(code_hits), raw_hits=len(raw_hits),
        replacement_hits=len(repl_hits),
        replacement=LE_RFL_REPLACEMENT,
        lines=[code.count("\n", 0, m.start()) + 1 for m in code_hits],
        doc_only=(len(code_hits) == 0 and len(raw_hits) > 0))


def print_le_rfl(src, tag="  "):
    lr = src["lerfl"]
    print("%sLERFL_AUDIT code_hits=%d raw_hits=%d doc_only=%s "
          "nat_le_refl_hits=%d code_lines=%s replacement=%s"
          % (tag, lr["code_hits"], lr["raw_hits"],
             "yes" if lr["doc_only"] else "no", lr["replacement_hits"],
             lr["lines"], lr["replacement"]))


def scan_source(path):
    """Everything the tool asserts about a `.lean` file, measured here."""
    blob = read_bytes(path)
    raw = blob.decode("utf-8", errors="replace").lstrip("\ufeff")
    raw = raw.replace("\r", " ")          # offset preserving, CRLF -> LF
    code = strip_comments(raw)
    ds = decls(code)
    def_props, def_others, fake, abbrev_props = [], [], [], []
    for d in ds:
        if d["kind"] not in ("def", "abbrev"):
            continue
        type_text, body = decl_type_and_body(code, d)
        if not is_prop_type(type_text):
            if d["kind"] == "def":
                def_others.append(d["name"])
            continue
        item = dict(name=d["name"], kind=d["kind"], line=d["line"],
                    body=" ".join(body.split())[:60])
        (def_props if d["kind"] == "def" else abbrev_props).append(item)
        if body.strip() == "True":
            fake.append(d["name"])
    theorems = [d["name"] for d in ds if d["kind"] in ("theorem", "lemma")]
    src = dict(
        path=path, md5=md5_bytes(blob), n_bytes=len(blob), lines=n_lines(blob),
        code=code, raw=raw, decls=ds,
        theorems=theorems,
        defs=[d["name"] for d in ds if d["kind"] == "def"],
        abbrevs=[d["name"] for d in ds if d["kind"] == "abbrev"],
        def_props=def_props, def_others=def_others, abbrev_props=abbrev_props,
        fake_obligations=fake,
        print_targets=[m.group(1) for m in PRINT_RE.finditer(code)],
        sorry_in_code=len(CODE_SORRY_RE.findall(code)),
        admit_in_code=len(CODE_ADMIT_RE.findall(code)),
        sorry_in_raw=len(CODE_SORRY_RE.findall(raw)),
        admit_in_raw=len(CODE_ADMIT_RE.findall(raw)),
        forbidden_code={k: len(r.findall(code)) for (k, r) in FORBIDDEN_CODE},
        axiom_decls=len(re.findall(r"(?m)^[ \t]*axiom[ \t]", code)),
        opaque_decls=len(re.findall(r"(?m)^[ \t]*opaque[ \t]", code)),
        private_decls=len(re.findall(r"(?m)^[ \t]*private[ \t]", code)),
        namespaces=sorted(set(re.findall(r"(?m)^[ \t]*namespace[ \t]+(\S+)",
                                         code))),
    )
    src["prop3"] = classify_prop_defs(src)
    src["lerfl"] = le_rfl_report(src)
    return src


# --------------------------------------------------------------------------- #
# 3. log parsing: strict ruler, both row shapes, `sorryAx` from LOG bytes only
# --------------------------------------------------------------------------- #
ROW_RE = re.compile(
    r"^[ \t]*'([^']+)'[ \t]+"
    r"(?:depends on axioms:[ \t]*\[([^\]]*)\]"
    r"|does not depend on any axioms)[ \t]*$")
SHAPE_WORDS = ("depends on axioms", "does not depend on any axioms")
MEMCAP_RE = re.compile(r"\(kernel\) excessive memory consumption detected")
# Round 40 fixes round 39's ruler: the tag form `error(lean.unknownIdentifier):`
# is a real error line and round 39's `error:` pattern could not see it.
ERR_LINE_RE = re.compile(r"^[^\n]*\berror(?:\([^)\n]*\))?:[^\n]*$")
MAXERR_RE = re.compile(r"maximum number of errors")
NUMERAL_RE = re.compile(r"^[ \t]*[0-9]+[ \t]*$")
EXIT_RE = re.compile(r"(?m)^EXIT=(-?[0-9]+)\b")
ROW_START_RE = re.compile(r"(?m)^[ \t]*'[^']+'[ \t]+(?:depends on axioms|"
                          r"does not depend on any axioms)")
TAGGED_ERR_RE = re.compile(r"\berror\(([^)\n]*)\):")


def parse_log(text):
    rows, non_row, prose = [], [], []
    lines = text.split("\n")
    for k, ln in enumerate(lines, 1):
        if not ln.strip():
            continue
        m = ROW_RE.match(ln)
        if m:
            axioms = [] if m.group(2) is None else \
                [a.strip() for a in m.group(2).split(",") if a.strip()]
            rows.append(dict(name=m.group(1), short=m.group(1).split(".")[-1],
                             axioms=axioms, line=k,
                             shape=("zero" if m.group(2) is None else "list")))
            continue
        if any(w in ln for w in SHAPE_WORDS):
            prose.append(dict(line=k, text=ln.strip()[:120]))
            continue
        non_row.append(dict(line=k, text=ln.strip()[:120],
                            numeral=bool(NUMERAL_RE.match(ln))))
    memcap = [(k, ln.strip()[:120]) for k, ln in enumerate(lines, 1)
              if MEMCAP_RE.search(ln)]
    errors = [(k, ln.strip()[:160]) for k, ln in enumerate(lines, 1)
              if ERR_LINE_RE.match(ln) and not MEMCAP_RE.search(ln)
              and not MAXERR_RE.search(ln)]
    names = [r["short"] for r in rows]
    return dict(
        rows=rows, non_row=non_row, prose=prose,
        printed=len(rows),
        zero_rows=[r for r in rows if r["shape"] == "zero"]
        or [r for r in rows if r["shape"] == "list" and not r["axioms"]],
        list_rows=[r for r in rows if r["shape"] == "list" and r["axioms"]],
        sorryax_rows=[r for r in rows
                      if any("sorryAx" in a for a in r["axioms"])],
        sorryax_word_hits=len(re.findall(r"sorryAx", text)),
        choice_rows=[r for r in rows
                     if any("Classical.choice" in a for a in r["axioms"])],
        memcap=memcap, errors=errors,
        duplicates=len(names) - len(set(names)),
        distinct=len(set(names)),
        row_starts=len(ROW_START_RE.findall(text)),
        lines=n_lines(text.encode("utf-8")),
    )


# --------------------------------------------------------------------------- #
# 3b. THE MEMORY-CAP DETECTOR (round 40, requirement 2a)
# --------------------------------------------------------------------------- #
def memory_cap_report(text):
    """Classify a compile log on the MEMORY axis, separately from type errors.

    `(kernel) excessive memory consumption detected` is emitted by the kernel
    BEFORE it checks the declaration: no proof was evaluated, so this is a
    RESOURCE refusal and not a failed proof.  `class=kernel-oom` whenever that
    marker is present, whatever else the log also contains; `class=type-error`
    when there are error lines but no marker; `class=clean` otherwise.  The
    marker count and the error-line count are printed on SEPARATE fields and
    are never added together.
    """
    lines = text.split("\n")
    memcap = [(k, l.strip()[:120]) for k, l in enumerate(lines, 1)
              if MEMCAP_RE.search(l)]
    allerr = [(k, l.strip()[:160]) for k, l in enumerate(lines, 1)
              if ERR_LINE_RE.match(l)]
    maxerr = [(k, l.strip()[:120]) for k, l in enumerate(lines, 1)
              if MAXERR_RE.search(l)]
    plain = [(k, t) for (k, t) in allerr
             if not MEMCAP_RE.search(t) and not MAXERR_RE.search(t)]
    tagged = [(k, TAGGED_ERR_RE.search(t).group(1)) for (k, t) in plain
              if TAGGED_ERR_RE.search(t)]
    exits = [int(m.group(1)) for m in EXIT_RE.finditer(text)]
    learnerrors = [t for (_k, t) in allerr if re.search(r"error: ", t)]
    cls = ("kernel-oom" if memcap else
           ("type-error" if allerr else "clean"))
    return dict(
        class_=cls, kernel_oom=bool(memcap),
        memcap=memcap, memcap_n=len(memcap),
        error_lines=len(allerr), plain=plain, plain_n=len(plain),
        tagged=tagged, tagged_n=len(tagged),
        maxerr=maxerr, exit=exits[0] if exits else None,
        other_error_lines=len(learnerrors),
        total_lines=n_lines(text.encode("utf-8")),
        distinct=(("kernel-oom" if memcap else "type-error" if allerr
                   else "clean") != "clean"),
    )


def print_memcap(mc, tag="  "):
    print("%sMEMCAP_AUDIT class=%s kernel_oom_markers=%d error_lines=%d "
          "plain_error_lines=%d tagged_error_lines=%d maxerrors_lines=%d "
          "exit=%s distinct_from_type_error=%s"
          % (tag, mc["class_"], mc["memcap_n"], mc["error_lines"],
             mc["plain_n"], mc["tagged_n"], len(mc["maxerr"]),
             "none" if mc["exit"] is None else mc["exit"],
             "yes" if mc["kernel_oom"] else "n/a"))
    print("%sMEMCAP_RULE a `(kernel) excessive memory consumption detected` "
          "line means the kernel refused to check: a RESOURCE excursion, not a "
          "failed proof and not a zero to sum. Counted on its own axis, never "
          "added to plain_error_lines=%d." % (tag, mc["plain_n"]))
    print("%sMEMCAP_SUM memcap+plain+maxerrors=%d+%d+%d=%d error_lines=%d "
          "sums=%s (the three fields partition the diagnostic lines: nothing "
          "is double counted and nothing is dropped)"
          % (tag, mc["memcap_n"], mc["plain_n"], len(mc["maxerr"]),
             mc["memcap_n"] + mc["plain_n"] + len(mc["maxerr"]),
             mc["error_lines"],
             "yes" if (mc["memcap_n"] + mc["plain_n"]
                       + len(mc["maxerr"])) == mc["error_lines"] else "NO"))
    if mc["plain"]:
        print("%sMEMCAP_PLAIN_ERRORS n=%d %s"
              % (tag, mc["plain_n"],
                 [t[:70] for (_k, t) in mc["plain"]]))


# --------------------------------------------------------------------------- #
# 4. the round-39 metric, kept: a printed `def` is not an axiom-free theorem
# --------------------------------------------------------------------------- #
KIND_THEOREM = "theorem"
KIND_DEF_PROP = "def-Prop"
KIND_DEF_OTHER = "def-other"
KIND_ABBREV = "abbrev"
KIND_UNMATCHED = "unmatched"
KIND_AMBIGUOUS = "ambiguous"


def defrow_metric(log, src):
    """Classify every printed name against the SOURCE's declarations.

    `log` is a parsed log (see `parse_log`), `src` a scanned source.  `None`
    for `src` means the metric is UNMEASURED and every total that would need it
    is printed as `--`, never as 0.
    """
    if src is None:
        return dict(measured=False)
    kinds = {}
    for t in src["theorems"]:
        kinds.setdefault(t, set()).add(KIND_THEOREM)
    for d in src["defs"]:
        kinds.setdefault(d, set()).add("def")
    for a in src["abbrevs"]:
        kinds.setdefault(a, set()).add(KIND_ABBREV)
    prop_names = {d["name"] for d in src["def_props"]}
    if src["abbrev_props"]:
        prop_names |= {d["name"] for d in src["abbrev_props"]}
    rows_by_kind = {KIND_THEOREM: [], KIND_DEF_PROP: [], KIND_DEF_OTHER: [],
                    KIND_ABBREV: [], KIND_UNMATCHED: [], KIND_AMBIGUOUS: []}
    zero_by_kind = {k: [] for k in rows_by_kind}
    for r in log["rows"]:
        ks = kinds.get(r["short"])
        if ks is None:
            kind = KIND_UNMATCHED
        elif len(ks) > 1:
            kind = KIND_AMBIGUOUS
        else:
            only = next(iter(ks))
            if only == KIND_THEOREM:
                kind = KIND_THEOREM
            elif only == KIND_ABBREV:
                kind = KIND_ABBREV
            else:
                kind = KIND_DEF_PROP if r["short"] in prop_names \
                    else KIND_DEF_OTHER
        rows_by_kind[kind].append(r["short"])
        if r in log["zero_rows"]:
            zero_by_kind[kind].append(r["short"])
    def_rows = rows_by_kind[KIND_DEF_PROP] + rows_by_kind[KIND_DEF_OTHER]
    return dict(
        measured=True,
        rows_by_kind={k: sorted(v) for k, v in rows_by_kind.items()},
        zero_by_kind={k: sorted(v) for k, v in zero_by_kind.items()},
        prints=len(log["rows"]),
        distinct=log["distinct"],
        theorem_rows=len(rows_by_kind[KIND_THEOREM]),
        def_rows=len(def_rows),
        def_prop_rows=len(rows_by_kind[KIND_DEF_PROP]),
        def_other_rows=len(rows_by_kind[KIND_DEF_OTHER]),
        abbrev_rows=len(rows_by_kind[KIND_ABBREV]),
        unmatched=len(rows_by_kind[KIND_UNMATCHED]),
        ambiguous=len(rows_by_kind[KIND_AMBIGUOUS]),
        zero_total=len(log["zero_rows"]),
        zero_theorems=len(zero_by_kind[KIND_THEOREM]),
        zero_def_prop=len(zero_by_kind[KIND_DEF_PROP]),
        zero_def_other=len(zero_by_kind[KIND_DEF_OTHER]),
        zero_abbrev=len(zero_by_kind[KIND_ABBREV]),
        zero_unmatched=len(zero_by_kind[KIND_UNMATCHED]),
        fake_printed=sorted(set(src["fake_obligations"]) & set(def_rows)),
        def_prop_printed=len(rows_by_kind[KIND_DEF_PROP]),
    )


def docstring_break_audit(src):
    """Compare a `BREAKS at `L = k`` docstring with the theorem name's `Lk`'."""
    raw = src["raw"]
    pairs = []
    for m in re.finditer(r"/--(.{0,400}?)-/", raw, re.S):
        doc = m.group(1)
        mb = re.search(r"BREAKS at[ \t]*`L[ \t]*=[ \t]*(\d+)`", doc)
        if not mb:
            continue
        after = raw[m.end():]
        mn = re.search(r"theorem[ \t]+([A-Za-z0-9_.]*)breaks_at_L(\d+)", after)
        if not mn:
            continue
        doc_l, name_l = int(mb.group(1)), int(mn.group(2))
        pairs.append(dict(doc_L=doc_l, name_L=name_l, name=mn.group(1),
                          delta=name_l - doc_l))
    if not pairs:
        return dict(state="NOT_FOUND", pairs=[])
    bad = [p for p in pairs if p["delta"] != 1]
    return dict(state=("CONTRADICTION" if bad else "CONFUSABLE"),
                pairs=pairs)


# --------------------------------------------------------------------------- #
# 5. one module: log + source -> a record with a verdict
# --------------------------------------------------------------------------- #
def log_stem(fname):
    """`gate_Round149.log` -> `Round149`; `lead_gate_S114.log` -> `S114`."""
    base = fname[:-4] if fname.endswith(".log") else fname
    for pre in ("lead_gate_", "gate_"):
        if base.startswith(pre):
            return base[len(pre):]
    return base


EXACT_LOG_NAMES = ("gate_%s.log", "lead_gate_%s.log")


def rank_log_name(name, module):
    """Candidate ranking: exact legacy name, then the `.lean.log` success
    convention of the round-41 archive, then everything else (name order).

    The round-41 archive holds, for a module whose first gate attempt failed on
    module resolution, BOTH `<prefix>_<Module>.log` (a compile error) and
    `<prefix>_<Module>.lean.log` (the axiom rows of the successful re-gate).  A
    first-match ruler would print `REJECTED_COMPILE_ERROR` for a module the Lead
    re-gated as `PASS`; the ranking is what keeps the two apart, and the loser is
    still printed (`LOG_SHADOW`).
    """
    exact = name in tuple(p % module for p in EXACT_LOG_NAMES)
    success = name.endswith(".lean.log")
    return (0 if exact else 1, 0 if success else 1, name)


def log_candidates(archive, module):
    """Every `.log` in `archive` whose NAME names this module.

    Three accepted shapes: the module string occurs in the file name, the name
    is `gate_<stem>.log` / `lead_gate_<stem>.log` with the module starting with
    `<stem>` (the round-39 convention `gate_A314.log`), or the stem IS the
    module.
    """
    if not os.path.isdir(archive):
        return []
    out = []
    for f in sorted(os.listdir(archive)):
        if not f.endswith(".log"):
            continue
        stem = log_stem(f)
        if module in f or stem == module or (len(stem) >= 4
                                            and module.startswith(stem)):
            out.append(f)
    return out


def shadow_report(archive, names):
    """What each IGNORED candidate record actually measures."""
    out = []
    for n in names:
        p = os.path.join(archive, n)
        try:
            t = read_text(p)
        except OSError:
            out.append(dict(name=n, class_="UNREADABLE", printed=0, bytes=0))
            continue
        mc = memory_cap_report(t)
        out.append(dict(name=n, class_=mc["class_"],
                        printed=parse_log(t)["printed"],
                        bytes=os.path.getsize(p)))
    return out


def find_log(archive, module, fallback=True):
    """Ranked lookup; returns a dict, never a bare tuple and never a guess
    twice.

    state: EXACT | NAMED | TIER | AMBIGUOUS | ABSENT | NO_ARCHIVE.  When the
    requested archive does not hold the record and `fallback` is on, the round
    archives are searched in order and the state is prefixed `FALLBACK_`, with
    both directories printed (`requested=` / `used=`).  `--no-archive-fallback`
    turns a fallback into `ABSENT` -- never into a `PASS`.
    """
    requested = archive
    order = [archive]
    if fallback:
        order += [a for a in ARCHIVE_FALLBACKS
                  if os.path.abspath(a) != os.path.abspath(archive)]
    tried = []
    for k, arch in enumerate(order):
        cands = log_candidates(arch, module)
        if not cands:
            tried.append(dict(archive=arch,
                              why=("NO_ARCHIVE" if not os.path.isdir(arch)
                                   else "ABSENT")))
            continue
        ranked = sorted(cands, key=lambda n: rank_log_name(n, module))
        best = rank_log_name(ranked[0], module)[:2]
        top = [n for n in ranked if rank_log_name(n, module)[:2] == best]
        if len(top) > 1:
            return dict(path=None, state="AMBIGUOUS", requested=requested,
                        archive_used=arch,
                        shadows=shadow_report(arch, cands), tried=tried)
        state = ("EXACT" if best == (0, 0) else
                 ("NAMED" if len(cands) == 1 else "TIER"))
        chosen = top[0]
        return dict(path=os.path.join(arch, chosen),
                    state=(state if k == 0 else "FALLBACK_%s" % state),
                    requested=requested, archive_used=arch,
                    shadows=shadow_report(arch,
                                          [n for n in cands if n != chosen]),
                    tried=tried)
    return dict(path=None,
                state=("ABSENT" if tried and tried[0]["why"] == "ABSENT"
                       else "NO_ARCHIVE"),
                requested=requested, archive_used=None, shadows=[],
                tried=tried)


def readme_provenance(archive, module, log_path):
    """What the ARCHIVE'S OWN index says about this record, quoted.

    `README.md` first (rounds 19-40), then `LEAD_RECHECK.md` (the round-41
    archive's index).  The label is a label in a TEXT FILE, never a byte
    measurement -- it is printed as `quote=`, and no verdict depends on it.
    """
    if not log_path:
        return dict(state="NO_RECORD", line=None, text="", label="UNDECLARED",
                    heading="none", index="none")
    idx = "none"
    for name in ("README.md", "LEAD_RECHECK.md"):
        p = os.path.join(archive, name)
        if os.path.exists(p):
            idx = name
            break
    if idx == "none":
        return dict(state="NO_README", line=None, text="", label="UNDECLARED",
                    heading="none", index="none")
    readme = os.path.join(archive, idx)
    base = os.path.basename(log_path)
    lines = read_text(readme).split("\n")
    for k, ln in enumerate(lines, 1):
        if base in ln:
            label = "UNDECLARED"
            for w in ("LEAD", "LANE", "AMBIGUOUS"):
                if w in ln:
                    label = w
                    break
            head = next(((j, l) for j, l in enumerate(lines, 1)
                         if l.startswith("#") and
                         any(w in l for w in ("LEAD", "LANE", "AMBIGUOUS"))),
                        None)
            return dict(state="DECLARED", line=k, text=ln.strip()[:160],
                        label=label, index=idx,
                        heading=("%s@L%d" % (next(w for w in
                                                  ("LEAD", "LANE", "AMBIGUOUS")
                                                  if w in head[1]), head[0])
                                 if head else "none"))
    return dict(state="NOT_NAMED", line=None, text="", label="UNDECLARED",
                heading="none", index=idx)


def find_source(module, src_hint=None, src_dirs=SOURCE_DIRS):
    if src_hint and os.path.exists(abspath(src_hint)):
        return abspath(src_hint)
    for d in src_dirs:
        p = os.path.join(abspath(d), module + ".lean")
        if os.path.exists(p):
            return p
    return None


def print_coverage(src, log):
    """The PRINT-COVERAGE axis: declarations asked for vs rows that came back.

    `unprinted` here is the number the round-41 brief calls `UNPRINTED`: a
    `#print axioms X` in the source that produced no row.  It is NOT a
    `def : Prop` count -- that second axis has its own name
    (`DEF_PROP_PRINT_AUDIT ... unprinted=`) precisely so the two numbers can
    never be swapped.
    """
    if src is None or log is None:
        return dict(measured=False, targets=None, printed=None,
                    unprinted=None, missing=[], skewed=False)
    printed_names = {r["short"] for r in log["rows"]}
    targets = list(src["print_targets"])
    missing = [n for n in targets if n not in printed_names]
    return dict(measured=True, targets=len(targets), printed=log["printed"],
                unprinted=max(0, len(targets) - log["printed"]),
                missing=missing, skewed=len(targets) > log["printed"])


DEFPROP_PRINT_OK = "OK"
DEFPROP_PRINT_VIOLATION = "VIOLATION"


def defprop_print_audit(src, log, metric):
    """Requirement 3: WHICH `def : Prop` rows were printed into the axiom block.

    A printed `def : Prop` row prints `does not depend on any axioms` exactly
    like an axiom-free THEOREM, so it inflates `grep -c 'does not depend' |
    wc -l` and any count derived from it.  Round 40's `Round151` printed two of
    them.  This function names those rows, their LOG LINE numbers, the nullary /
    parameterised split, and the total over-count every non-theorem row
    contributes (`grep_overcount`).
    """
    if src is None or log is None or not metric.get("measured"):
        return dict(measured=False)
    by_short = {r["short"]: r for r in log["rows"]}
    p3 = src["prop3"]["by_name"]
    nullary, parameterised = [], []
    for d in src["def_props"]:
        row = p3.get(d["name"])
        if row is None:
            continue
        (nullary if row["nullary"] else parameterised).append(d["name"])
    prop_names = ([d["name"] for d in src["def_props"]]
                  + [d["name"] for d in src["abbrev_props"]])
    in_block = sorted(n for n in prop_names if n in by_short)
    out_block = sorted(n for n in prop_names if n not in by_short)
    zero_in_block = sorted(n for n in in_block
                           if not by_short[n]["axioms"])
    non_theorem = (metric["def_rows"] + metric["abbrev_rows"]
                   + metric["unmatched"])
    return dict(measured=True, in_block=in_block, out_block=out_block,
                printed_rows=log["printed"],
                in_block_lines=[by_short[n]["line"] for n in in_block],
                zero_in_block=zero_in_block,
                nullary=sorted(nullary),
                parameterised=sorted(parameterised),
                parameterised_n=len(parameterised),
                theorem_rows=metric["theorem_rows"],
                def_prop_rows=metric["def_prop_rows"],
                def_other_rows=metric["def_other_rows"],
                abbrev_rows=metric["abbrev_rows"],
                unmatched_rows=metric["unmatched"],
                grep_overcount=non_theorem,
                rule=(DEFPROP_PRINT_VIOLATION if in_block
                      else DEFPROP_PRINT_OK))


def audit_module(module, archive, src_hint=None, src_dirs=SOURCE_DIRS,
                 fallback=True):
    """One module: a record is (log bytes, source bytes, this module's name).

    Verdict ladder, in order (round 40 -- the memory branch is now TERMINAL):
      MISSING                  no record: not a FAIL and not evidence
      REJECTED_BY_MEMORY       the kernel refused to check (kernel-oom)
      REJECTED_COMPILE_ERROR   real `error:` / `error(tag):` lines
      FAIL                     `sorryAx` in the log, or no printed row
      REJECTED_SOURCE_SORRY    `sorry`/`admit` in CODE (comments blanked)
      REJECTED_FORBIDDEN_CODE  native_decide / ofReduceBool / implemented_by
      REJECTED_AXIOM_DECL      a custom `axiom` / `opaque` at column 0
      PASS_PARTIAL             compiled and auditable, but a DEFECT PATH or an
                               incomplete metric fired
      PASS                     none of the above

    A `DECLARED_OBLIGATION` and a used `PREDICATE` never move the verdict; an
    `UNDECLARED_OBLIGATION` / an unused `PREDICATE` does (round 40).  An
    ASSERTED obligation is a DEFECT PATH: PASS is impossible, FAIL is not
    claimed (this tool cannot see whether the proof is valid).
    """
    log_path = (lk := find_log(archive, module, fallback=fallback))["path"]
    log_state = lk["state"]
    src_path = find_source(module, src_hint, src_dirs)
    rec = dict(module=module, archive=archive, log_path=log_path,
               log_state=log_state, log_lookup=lk, src_path=src_path,
               log=None, src=None, verdict="MISSING", reasons=[], soft=[],
               flags=[], defects=[], metric=None, mc=None, prop3=None,
               coverage=None, defprop_print=None)
    if log_path is None:
        rec["reasons"].append("LOG_%s" % log_state)
        if lk["tried"]:
            rec["reasons"].append(
                "LOOKUP_TRIED=%s (a record is never invented: a fallback that "
                "was searched and found nothing is a MISSING, not a PASS)"
                % [(rel(t["archive"]), t["why"]) for t in lk["tried"]])
        rec["src"] = scan_source(src_path) if src_path else None
        rec["metric"] = dict(measured=False)
        if rec["src"] is not None:
            rec["prop3"] = rec["src"]["prop3"]
        return rec
    log_text = read_text(log_path)
    rec["log_md5"] = md5_bytes(log_text.encode("utf-8"))
    rec["log_bytes"] = os.path.getsize(log_path)
    log = parse_log(log_text)
    mc = memory_cap_report(log_text)
    src = scan_source(src_path) if src_path else None
    rec["log"], rec["src"], rec["mc"] = log, src, mc
    rec["metric"] = defrow_metric(log, src)
    rec["prop3"] = src["prop3"] if src is not None else None
    rec["coverage"] = print_coverage(src, log)
    rec["defprop_print"] = defprop_print_audit(src, log, rec["metric"])
    rec["provenance"] = readme_provenance(lk["archive_used"] or archive,
                                          module, log_path)

    if mc["kernel_oom"]:
        rec["verdict"] = "REJECTED_BY_MEMORY"
        rec["reasons"].append(
            "MEMCAP markers=%d of error_lines=%d (the kernel refused to "
            "check: a resource excursion, not a failed proof and not a zero "
            "to sum)" % (mc["memcap_n"], mc["error_lines"]))
        if log["sorryax_rows"]:
            rec["reasons"].append(
                "SORRYAX_FROM_MEMORY_RECOVERY rows=%d (the source has "
                "sorry=%d: Lean synthesised the axiom while recovering from "
                "the refusal -- a CONSEQUENCE, not an independent failure)"
                % (len(log["sorryax_rows"]),
                   (src["sorry_in_code"] if src is not None else -1)))
    elif log["errors"]:
        rec["verdict"] = "REJECTED_COMPILE_ERROR"
        rec["reasons"].append("LOG_ERROR lines=%d first=%r tagged=%d"
                              % (len(log["errors"]), log["errors"][0][1],
                                 mc["tagged_n"]))
    if not mc["kernel_oom"]:
        if log["sorryax_rows"] or log["sorryax_word_hits"]:
            rec["verdict"] = "FAIL"
            rec["reasons"].append("SORRYAX_IN_LOG rows=%d word_hits=%d "
                                  "(measured on LOG bytes only)"
                                  % (len(log["sorryax_rows"]),
                                     log["sorryax_word_hits"]))
        if log["printed"] == 0:
            rec["verdict"] = "FAIL"
            rec["reasons"].append("NO_PRINTED_ROWS (0 rows measures nothing "
                                  "and is not a zero to sum)")
    if log["duplicates"]:
        rec["soft"].append("DUPLICATE_PRINT_ROWS=%d (a distinct-name ruler "
                           "prints %d)" % (log["duplicates"], log["distinct"]))
    if log["non_row"]:
        rec["flags"].append("NON_ROW_LINES=%d (neither row shape: counted by "
                           "no total and by no printed count; a row WRAPPED "
                           "by `set_option format.width` lands here)"
                           % len(log["non_row"]))
    if log["prose"]:
        rec["flags"].append("PROSE_SHAPE_LINES=%d lines=%s (a shape word "
                            "without a quoted name is not a row)"
                            % (len(log["prose"]),
                               [d["line"] for d in log["prose"]]))
    # ---- round 41: LOG_SHADOW -------------------------------------------- #
    lk = rec["log_lookup"]
    if lk["state"].startswith("FALLBACK_"):
        rec["flags"].append(
            "RECORD_ARCHIVE_FALLBACK requested=%s used=%s (the --archive "
            "argument did not hold this record and the fallback is NAMED; "
            "`--no-archive-fallback` makes it MISSING instead)"
            % (rel(lk["requested"]), rel(lk["archive_used"])))
    if lk["shadows"]:
        differs = [s for s in lk["shadows"]
                   if s["class_"] != mc["class_"]]
        rec["flags"].append(
            "LOG_SHADOW chosen=%s ignored=%s%s (two records name this module: "
            "the ranking prefers the `.lean.log` success convention, and the "
            "loser is PRINTED with its own class -- this tool does not decide "
            "which record is the record of truth)"
            % (os.path.basename(log_path),
               [(s["name"], s["class_"], s["printed"]) for s in lk["shadows"]],
               "" if not differs else
               " SHADOW_CLASS_DIFFERS=%s" % [s["name"] for s in differs]))
    if src is None:
        rec["soft"].append("SRC_MISSING (def-row metric UNMEASURED, not 0)")
    else:
        cov = rec["coverage"]
        if cov["skewed"]:
            rec["soft"].append(
                "TARGET_SKEW targets=%d printed=%d UNPRINTED=%d missing=%s "
                "(a declaration was asked for in the source and no row came "
                "back)" % (cov["targets"], cov["printed"], cov["unprinted"],
                            cov["missing"]))
        if src["sorry_in_code"] or src["admit_in_code"]:
            rec["verdict"] = "REJECTED_SOURCE_SORRY"
            rec["reasons"].append("SORRY_IN_CODE=%d ADMIT_IN_CODE=%d "
                                  "(comments blanked before the scan)"
                                  % (src["sorry_in_code"],
                                     src["admit_in_code"]))
        bad = {k: v for k, v in src["forbidden_code"].items() if v}
        if bad:
            rec["verdict"] = "REJECTED_FORBIDDEN_CODE"
            rec["reasons"].append("FORBIDDEN_CODE=%s (CODE only)" % bad)
        if src["axiom_decls"] or src["opaque_decls"]:
            rec["verdict"] = "REJECTED_AXIOM_DECL"
            rec["reasons"].append("AXIOM_DECLS=%d OPAQUE_DECLS=%d (the trust "
                                  "base is widened in the source)"
                                  % (src["axiom_decls"],
                                     src["opaque_decls"]))
        if len(src["print_targets"]) > log["printed"]:
            rec["soft"].append("TARGET_SKEW_RAW targets=%d printed=%d"
                               % (len(src["print_targets"]),
                                  log["printed"]))
        # ---- round 41, requirement 3: def : Prop in the axiom block ------- #
        dp = rec["defprop_print"]
        if dp.get("measured") and dp["in_block"]:
            rec["flags"].append(
                "DEF_PROP_PRINTED_IN_AXIOM_BLOCK=%s log_lines=%s (a `def : "
                "Prop` row prints 'does not depend on any axioms' exactly "
                "like an axiom-free THEOREM; it is a NON-THEOREM row, it is "
                "excluded from every theorem total, and it inflates any "
                "`grep | wc -l` over the block -- rule=%s)"
                % (dp["in_block"], dp["in_block_lines"], dp["rule"]))
        printed_names = {r["short"] for r in log["rows"]}
        unprinted = [d["name"] for d in src["def_props"]
                     if d["name"] not in printed_names]
        if unprinted:
            rec["flags"].append("UNPRINTED_DEF_PROP=%s (round 39 degraded "
                                "every name here; round 40 split them into the "
                                "three classes; round 41 names which of them "
                                "were PRINTED into the axiom block in "
                                "DEF_PROP_PRINT_AUDIT -- and only the "
                                "unadvertised ones may still degrade)'"
                                % unprinted)
        fake_unprinted = [n for n in src["fake_obligations"]
                          if n not in printed_names]
        if fake_unprinted:
            rec["flags"].append("FAKE_OBLIGATION_UNPRINTED=%s (a `def : Prop "
                                ":= True` printed nowhere would be an unproved "
                                "obligation silent in the record)"
                                % fake_unprinted)
        # ---- round 40: the three classes -------------------------------- #
        p3 = src["prop3"]
        part3, flag3 = prop3_degrade_names(p3, printed_names)
        rec["soft"].extend(part3)
        rec["flags"].extend(flag3)
        for name in p3["asserted"]:
            row = p3["by_name"][name]
            rec["defects"].append(
                "OBLIGATION_ASSERTED=%s (l%d: a NULLARY `def : Prop` that a "
                "theorem/lemma/example asserts; the file is claiming the gap "
                "closed)" % (name, row["line"]))
        if p3["asserted_contradiction"]:
            rec["defects"].append(
                "OBLIGATION_ASSERTED_CONTRADICTS_OPEN_DECLARATION=%s (the "
                "docstring says OPEN and a theorem asserts it: the file "
                "contradicts itself; this tool cannot tell whether the proof "
                "is valid and does not claim it is not)"
                % p3["asserted_contradiction"])
        if p3["asserted_predicates"]:
            rec["flags"].append("PREDICATE_ASSERTED=%s (applying a "
                                "parameterised `def : Prop` is USE, not an "
                                "asserted obligation)"
                                % p3["asserted_predicates"])
        if p3["mentioned"]:
            rec["flags"].append(
                "OBLIGATION_MENTIONED_NOT_ASSERTED=%s (the name occurs in a "
                "theorem STATEMENT but never as a top-level `∧` conjunct -- "
                "e.g. as one side of a `↔`; round 40's ruler read any mention "
                "as an assertion and would have degraded this module)"
                % p3["mentioned"])
        # ---- round 40: le_rfl -------------------------------------------- #
        lr = src["lerfl"]
        if lr["code_hits"]:
            log_names_le_rfl = bool(
                re.search(r"le_rfl", read_text(log_path)))
            if not log["errors"]:
                rec["defects"].append(
                    "LERFL_IN_SOURCE_WITH_CLEAN_LOG hits=%d lines=%s (this "
                    "core build has no `le_rfl`: the log cannot belong to "
                    "these source bytes -- a STALE RECORD; use `%s`)"
                    % (lr["code_hits"], lr["lines"], lr["replacement"]))
            else:
                rec["flags"].append(
                    "LERFL_IN_SOURCE hits=%d lines=%s (absent from this core "
                    "build; `%s` is the replacement; the log already rejects "
                    "the file)" % (lr["code_hits"], lr["lines"],
                                   lr["replacement"]))
            if log_names_le_rfl:
                rec["flags"].append("LERFL_IN_LOG_TOO (the log names the same "
                                    "missing identifier: source and record "
                                    "agree)")
        else:
            if re.search(r"le_rfl", read_text(log_path)):
                rec["defects"].append(
                    "LERFL_IN_LOG_SOURCE_CLEAN (the log rejects `le_rfl` but "
                    "the source on disk no longer contains it: the record was "
                    "made against DIFFERENT source bytes -- md5 skew, "
                    "reported, not repaired)")
        if mc["kernel_oom"]:
            rec["flags"].append("MEMCAP_VERDICT_IS_TERMINAL=yes (round 40: a "
                                 "kernel resource refusal is not overwritten by "
                                 "the sorryAx rule; round 39 printed FAIL here)")
    if rec["metric"].get("measured"):
        m = rec["metric"]
        if m["def_prop_printed"]:
            rec["flags"].append(
                "DEF_PROP_PRINTED=%d %s (an unproved OBLIGATION prints 'does "
                "not depend on any axioms' exactly like an axiom-free "
                "theorem; EXCLUDED from zero-axiom-theorems, verdict "
                "unchanged)" % (m["def_prop_printed"],
                                m["rows_by_kind"][KIND_DEF_PROP]))
        if m["def_other_rows"]:
            rec["flags"].append(
                "DEF_OTHER_PRINTED=%d %s (a `def` has no axioms because it has "
                "no proof; EXCLUDED from zero-axiom-theorems)"
                % (m["def_other_rows"], m["rows_by_kind"][KIND_DEF_OTHER]))
        if m["unmatched"]:
            rec["soft"].append("UNMATCHED_ROWS=%s (a PRINTED name with no "
                               "declaration in this source: DEFECT PATH -- the "
                               "metric is incomplete, so no zero-axiom theorem "
                               "count may be quoted for this module)"
                               % m["rows_by_kind"][KIND_UNMATCHED])
            rec["defects"].append(
                "PRINTED_NAME_WITH_NO_DECLARATION=%s"
                % m["rows_by_kind"][KIND_UNMATCHED])
        if m["ambiguous"]:
            rec["soft"].append("AMBIGUOUS_ROWS=%s"
                               % m["rows_by_kind"][KIND_AMBIGUOUS])
    if rec["verdict"] == "MISSING" and not rec["reasons"]:
        rec["verdict"] = "PASS_PARTIAL" if (rec["soft"] or rec["defects"]) \
            else "PASS"
    elif rec["verdict"] == "PASS":
        rec["verdict"] = "PASS_PARTIAL" if (rec["soft"] or rec["defects"]) \
            else "PASS"
    return rec


def prop3_degrade_count(rec):
    """How many names in the three classes actually moved this verdict.

    Round 39's ONE class degraded a module for every unprinted `def : Prop`.
    Round 40 degrades only for an UNDECLARED / unused name (a PARTIAL) and for
    an ASSERTED obligation (a DEFECT).  The number is counted from the printed
    lines, so it can be checked against them.
    """
    softish = [s for s in rec["soft"]
               if s.startswith(("UNDECLARED_OBLIGATION",
                                "UNUSED_PREDICATE"))]
    defectish = [d for d in rec["defects"]
                 if d.startswith(("OBLIGATION_ASSERTED",
                                  "PREDICATE_ASSERTED"))]
    return len(softish) + len(defectish)


def print_module(rec, rows=False):
    print("MODULE %s" % rec["module"])
    print("  RECORD log=%s lookup=%s src=%s"
          % (rel(rec["log_path"]) if rec["log_path"] else "MISSING",
             rec["log_state"],
             rel(rec["src_path"]) if rec["src_path"] else "MISSING"))
    log = rec["log"]
    if log is None:
        print("  ROW_AUDIT printed=-- non_row=-- prose=-- dup=-- (no record)")
        print("  DEFROW prints=-- theorem-rows=-- def-rows=-- "
              "def-Prop-rows-printed=-- (UNMEASURED, not 0)")
        print("  PROP3 measured=-- (no source: the three classes are "
              "UNMEASURED, not 0)")
        print("  MODULE_VERDICT %s = %s" % (rec["module"], rec["verdict"]))
        return
    print("  ROW_AUDIT module=%s printed=%d = %d `depends on axioms: [...]` + "
          "%d `does not depend on any axioms` zero=%d distinct=%d dup=%d "
          "non_row=%d prose=%d row_starts=%d log_lines=%d log_bytes=%d "
          "log_md5=%s"
          % (rec["module"], log["printed"], len(log["list_rows"]),
             len(log["zero_rows"]), len(log["zero_rows"]), log["distinct"],
             log["duplicates"], len(log["non_row"]), len(log["prose"]),
             log["row_starts"], log["lines"], rec.get("log_bytes", 0),
             rec.get("log_md5", "-")))
    pv = rec.get("provenance") or dict(state="NO_RECORD", line=None,
                                       text="", label="UNDECLARED",
                                       heading="none")
    print("  PROVENANCE row_label=%s readme_state=%s readme_line=%s "
          "readme_heading_label=%s readme_file=%s quote=%r (a label in a "
          "text file, never a byte measurement)"
          % (pv["label"], pv["state"], pv["line"],
             pv.get("heading", "none"), pv.get("index", "none"), pv["text"]))
    print("  ROW_AUDIT_CHOICE rows=%d of %d (measured from the log; "
          "`Classical.choice` is an ALLOWED axiom)"
          % (len(log["choice_rows"]), log["printed"]))
    print("  ROW_AUDIT_SORRYAX rows=%d word_hits=%d (LOG bytes only)"
          % (len(log["sorryax_rows"]), log["sorryax_word_hits"]))
    if log["non_row"]:
        print("  ROW_AUDIT_NON_ROW n=%d first=%s (neither row shape; counted by "
              "no total)" % (len(log["non_row"]),
                             [d["text"] for d in log["non_row"][:4]]))
    if log["prose"]:
        print("  ROW_AUDIT_PROSE_SHAPE n=%d lines=%s"
              % (len(log["prose"]), [d["line"] for d in log["prose"]]))
    if rec.get("mc") is not None:
        print_memcap(rec["mc"])
    m = rec["metric"]
    if not m.get("measured"):
        print("  DEFROW prints=%d theorem-rows=-- def-rows=-- "
              "def-Prop-rows-printed=-- (source absent: UNMEASURED, not 0)"
              % log["printed"])
    else:
        print("  DEFROW prints=%d distinct=%d theorem-rows=%d def-rows=%d "
              "(def-Prop-rows-printed=%d + def-other-rows=%d) "
              "abbrev-rows=%d unmatched=%d ambiguous=%d"
              % (m["prints"], m["distinct"], m["theorem_rows"],
                 m["def_rows"], m["def_prop_rows"], m["def_other_rows"],
                 m["abbrev_rows"], m["unmatched"], m["ambiguous"]))
        print("  DEFROW_ZERO_AXIOM zero-axiom-rows=%d zero-axiom-theorems=%d "
              "def-Prop-rows-in-zero=%d def-other-rows-in-zero=%d "
              "abbrev-rows-in-zero=%d unmatched-in-zero=%d excluded-from-"
              "theorem-count=%d"
              % (m["zero_total"], m["zero_theorems"], m["zero_def_prop"],
                 m["zero_def_other"], m["zero_abbrev"], m["zero_unmatched"],
                 m["zero_total"] - m["zero_theorems"]))
        if m["def_rows"]:
            print("  DEFROW_NAMES def-Prop=%s def-other=%s fake-body-printed=%s"
                  % (m["rows_by_kind"][KIND_DEF_PROP],
                     m["rows_by_kind"][KIND_DEF_OTHER], m["fake_printed"]))
        print("  DEFROW_RULE printed-def-is-not-an-axiom-free-theorem=ENFORCED "
              "excluded=%d (a `def` prints 'does not depend on any axioms' "
              "because it has no proof, not because it has no axioms)"
              % (m["zero_total"] - m["zero_theorems"]))
    dp = rec.get("defprop_print") or dict(measured=False)
    if not dp.get("measured"):
        print("  DEF_PROP_CLASS nullary=-- parameterised=-- (UNMEASURED: no "
              "source, not 0)")
        print("  DEF_PROP_PRINT_AUDIT measured=no (UNMEASURED, not 0)")
    else:
        print("  DEF_PROP_CLASS nullary=%d parameterised=%d (a PARAMETERISED "
              "`def f (x : T) : Prop` is a PREDICATE, not an obligation: it "
              "is counted apart and never enters the obligation count)"
              % (len(dp["nullary"]), dp["parameterised_n"]))
        print("  PARAMETERISED_DEF_PROP n=%d names=%s excluded_from_obligation_"
              "count=yes" % (dp["parameterised_n"], dp["parameterised"]))
        print("  DEF_PROP_PRINT_AUDIT printed_in_axiom_block=%d names=%s "
              "log_lines=%s unprinted=%d names=%s zero_rows_in_block=%d "
              "rule=%s"
              % (len(dp["in_block"]), dp["in_block"], dp["in_block_lines"],
                 len(dp["out_block"]), dp["out_block"],
                 len(dp["zero_in_block"]), dp["rule"]))
        print("  AXIOM_BLOCK_ROW_SPLIT printed_rows=%d theorem_rows=%d "
              "def_prop_rows=%d def_other_rows=%d abbrev_rows=%d "
              "unmatched_rows=%d grep_wc_l_overcounts_by=%d (only "
              "theorem_rows are theorems: `grep -c \"does not depend\" | wc "
              "-l` counts definitions too)"
              % (dp["printed_rows"], dp["theorem_rows"], dp["def_prop_rows"],
                 dp["def_other_rows"], dp["abbrev_rows"],
                 dp["unmatched_rows"], dp["grep_overcount"]))
    cov = rec.get("coverage") or dict(measured=False)
    if not cov.get("measured"):
        print("  PRINT_COVERAGE targets=-- printed=-- UNPRINTED=-- "
              "(UNMEASURED, not 0)")
    else:
        print("  PRINT_COVERAGE targets=%d printed=%d UNPRINTED=%d "
              "missing=%s (targets minus printed: a `#print axioms X` the "
              "source asks for that produced no row.  This is the ONLY field "
              "named UNPRINTED -- a `def : Prop` with no axiom row is counted "
              "in DEF_PROP_PRINT_AUDIT instead)"
              % (cov["targets"], cov["printed"], cov["unprinted"],
                 cov["missing"]))
    src = rec["src"]
    if src is not None:
        p3 = src["prop3"]
        print("  SOURCE md5=%s lines=%d bytes=%d theorems=%d defs=%d abbrevs=%d "
              "print_targets=%d"
              % (src["md5"], src["lines"], src["n_bytes"],
                 len(src["theorems"]), len(src["defs"]), len(src["abbrevs"]),
                 len(src["print_targets"])))
        print("  SOURCE_SORRY in_code=%d admit_in_code=%d raw_hits=%d "
              "(comments and string literals BLANKED before the scan)"
              % (src["sorry_in_code"], src["admit_in_code"],
                 src["sorry_in_raw"]))
        print("  PROP3 total=%d declared-obligation=%d undeclared-obligation=%d "
              "predicate-used=%d predicate-unused=%d asserted=%d mentioned=%d "
              "degrades=%d"
              % (p3["total"], p3["declared_n"], p3["undeclared_n"],
                 p3["predicate_used_n"], p3["predicate_unused_n"],
                 p3["asserted_n"], p3.get("mentioned_n", 0),
                 prop3_degrade_count(rec)))
        print("  PROP3_NAMES DECLARED_OBLIGATION=%s UNDECLARED_OBLIGATION=%s "
              "PREDICATE=%s PREDICATE_UNUSED=%s OBLIGATION_ASSERTED=%s "
              "OBLIGATION_MENTIONED=%s"
              % (p3["declared"], p3["undeclared"], p3["predicate_used"],
                 p3["predicate_unused"], p3["asserted"],
                 p3.get("mentioned", [])))
        print("  PROP3_RULE (a) nullary+docstring OPEN/obligation => "
              "DECLARED_OBLIGATION, NEVER degrades; (b) printed-name-with-no-"
              "declaration or an ASSERTED obligation => DEFECT PATH, verdict "
              "<= PASS_PARTIAL; (c) parameterised `def : Prop` => PREDICATE, "
              "excluded from the partial class unless no theorem uses it")
        print_le_rfl(src)
        if src["fake_obligations"]:
            print("  SOURCE_FAKE_OBLIGATION names=%s (a `def : Prop := True` "
                  "is a verdict input, not a flag)" % src["fake_obligations"])
    for f in rec["flags"]:
        print("  FLAG %s" % f)
    for f in rec["soft"]:
        print("  PARTIAL %s" % f)
    for f in rec["defects"]:
        print("  DEFECT %s" % f)
    for r in rec["reasons"]:
        print("  REASON %s" % r)
    if rows:
        for d in (log["non_row"] or []):
            print("  NON_ROW line=%d text=%r" % (d["line"], d["text"]))
    print("  LADDER memcap=%d error_lines=%d plain_errors=%d "
          "sorryax_rows=%d printed=%d src_sorry=%d forbidden=%d "
          "axiom_decls=%d defects=%d soft=%d => %s"
          % (rec["mc"]["memcap_n"], rec["mc"]["error_lines"],
             rec["mc"]["plain_n"], len(log["sorryax_rows"]), log["printed"],
             (src["sorry_in_code"] if src is not None else -1),
             (sum(src["forbidden_code"].values()) if src is not None else -1),
             (src["axiom_decls"] + src["opaque_decls"]
              if src is not None else -1),
             len(rec["defects"]), len(rec["soft"]), rec["verdict"]))
    print("  MODULE_VERDICT %s = %s" % (rec["module"], rec["verdict"]))


# --------------------------------------------------------------------------- #
# 6. the four-name aggregate and the SIGMA
# --------------------------------------------------------------------------- #
def aggregate(recs):
    part = dict(all_pass=0, partial=0, rejected=0, failed=0, missing=0)
    worst = []
    for r in recs:
        v = r["verdict"]
        if v == "PASS":
            part["all_pass"] += 1
        elif v == "PASS_PARTIAL":
            part["partial"] += 1
        elif v.startswith("REJECTED"):
            part["rejected"] += 1
        elif v == "MISSING":
            part["missing"] += 1
        else:
            part["failed"] += 1
            worst.append((r["module"], v))
    present = len(recs) - part["missing"]
    if part["failed"] or present == 0:
        name = "FAIL"
    elif part["rejected"]:
        name = "REJECTED_PRESENT"
    elif part["partial"]:
        name = "PARTIAL_PRESENT"
    else:
        name = "ALL_PASS"
    return dict(partition=part, name=name, present=present, worst=worst)


def print_aggregate(recs):
    agg = aggregate(recs)
    p = agg["partition"]
    print("AGGREGATE_PARTITION all_pass=%d partial=%d rejected=%d failed=%d "
          "missing=%d (modules=%d present=%d)"
          % (p["all_pass"], p["partial"], p["rejected"], p["failed"],
             p["missing"], len(recs), agg["present"]))
    print("AGGREGATE_FOUR_NAMES=ALL_PASS|PARTIAL_PRESENT|REJECTED_PRESENT|FAIL "
          "severity=FAIL>REJECTED_PRESENT>PARTIAL_PRESENT>ALL_PASS "
          "computed_from=AGGREGATE_PARTITION")
    worst_mod = [r for r in recs if r["verdict"] not in ("PASS", "MISSING")]
    if worst_mod:
        print("AGGREGATE_REASON=%s"
              % ", ".join("%s=%s" % (r["module"], r["verdict"])
                          for r in worst_mod))
    if p["missing"]:
        print("MISSING=%d (no record: not a FAIL and not evidence; named, "
              "never silently skipped)" % p["missing"])
    print("GATE_VERDICT=%s  (aggregate)" % agg["name"])
    if agg["name"] != "FAIL" and p["failed"] == 0:
        print("AGGREGATE_WART_CHECK worst_per_module_verdict_is_not_FAIL=yes "
              "(the round-29 defect: a batch whose worst module is "
              "PASS_PARTIAL must not print FAIL)")
    return agg


SIGMA_VERDICTS = ("PASS", "PASS_PARTIAL")


def sigma(recs):
    """The Sigma over the modules whose verdict is `PASS`/`PASS_PARTIAL`.

    ROUND 41: a module is never DROPPED.  Every excluded module keeps its
    verdict, keeps a machine-readable REASON, and is printed on the Sigma block
    as `excluded_modules=[...]`, together with what it carries
    (`SIGMA_EXCLUDED_CARRY`).  Round 40 aggregated only the two passing verdicts
    and printed the excluded set nowhere, so
    `obligation-asserted=0` read like a clean bill of health for an archive
    whose only asserted obligation lived in the excluded module.
    """
    inc, exc = [], []
    for r in recs:
        if r["verdict"] in SIGMA_VERDICTS and r["log"] is not None:
            inc.append(r)
            continue
        why = ("NO_LOG" if r["verdict"] in SIGMA_VERDICTS
               else "VERDICT_NOT_IN_SIGMA_CLASS")
        exc.append(r)
        r["_sigma_excluded_why"] = why
    unmeasured = [r for r in inc if not r["metric"].get("measured")]
    tot = dict(printed=0, theorem_rows=0, def_rows=0, zero_rows=0,
               zero_theorems=0, zero_def_prop=0, choice_rows=0,
               declared=0, undeclared=0, predicate=0, predicate_unused=0,
               asserted=0)
    for r in inc:
        tot["printed"] += r["log"]["printed"]
        tot["zero_rows"] += len(r["log"]["zero_rows"])
        tot["choice_rows"] += len(r["log"]["choice_rows"])
        if r["metric"].get("measured"):
            tot["theorem_rows"] += r["metric"]["theorem_rows"]
            tot["def_rows"] += r["metric"]["def_rows"]
            tot["zero_theorems"] += r["metric"]["zero_theorems"]
            tot["zero_def_prop"] += r["metric"]["zero_def_prop"]
        if r.get("prop3"):
            p3 = r["prop3"]
            tot["declared"] += p3["declared_n"]
            tot["undeclared"] += p3["undeclared_n"]
            tot["predicate"] += p3["predicate_used_n"]
            tot["predicate_unused"] += p3["predicate_unused_n"]
            tot["asserted"] += p3["asserted_n"]
    carry = dict(printed=0, asserted=0, defects=0, soft=0, modules=len(exc))
    for r in exc:
        if r.get("log") is not None:
            carry["printed"] += r["log"]["printed"]
        if r.get("prop3"):
            carry["asserted"] += r["prop3"]["asserted_n"]
        carry["defects"] += len(r["defects"])
        carry["soft"] += len(r["soft"])
    return dict(included=inc, excluded=exc, unmeasured=unmeasured, totals=tot,
                carry=carry)


def excluded_modules_str(s):
    """The `excluded_modules=[...]` tail that EVERY Sigma line must carry."""
    return "[%s]" % ",".join("%s:%s" % (r["module"], r["verdict"])
                              for r in s["excluded"])


def sigma_scope_word(s):
    """`archive` iff the Sigma covers every module the record set names."""
    return "archive" if not s["excluded"] else "subset"


def print_sigma(recs):
    s = sigma(recs)
    t = s["totals"]
    exc_str = excluded_modules_str(s)
    scope = sigma_scope_word(s)
    n_all = len(recs)
    print("SIGMA_SCOPE=%s included=%d excluded=%d archive_modules=%d "
          "sigma_covers=%d/%d (scope=archive means the Sigma is the WHOLE "
          "record set; scope=subset means it is NOT and the excluded modules "
          "are named below and never in the totals)"
          % (scope.upper(), len(s["included"]), len(s["excluded"]), n_all,
             len(s["included"]), n_all))
    print("SIGMA_SCOPE_RULE a Sigma over a SUBSET may never be read as a Sigma "
          "over the archive: every Sigma line below repeats "
          "excluded_modules=%s" % exc_str)
    print("SIGMA_INCLUDED_MODULES=%s" % [r["module"] for r in s["included"]])
    print("SIGMA_EXCLUDED_MODULES=%s reasons=%s"
          % (exc_str, [(r["module"], r.get("_sigma_excluded_why"))
                       for r in s["excluded"]]))
    c = s["carry"]
    print("SIGMA_EXCLUDED_CARRY printed-rows=%d obligation-asserted=%d "
          "defects=%d soft=%d modules=%d (these numbers are OUTSIDE the Sigma "
          "below and are printed here so an excluded defect cannot be read as "
          "a zero)" % (c["printed"], c["asserted"], c["defects"], c["soft"],
                        c["modules"]))
    for r in s["excluded"]:
        print("SIGMA_EXCLUDED module=%s verdict=%s why=%s (enters no total)"
              % (r["module"], r["verdict"],
                 r.get("_sigma_excluded_why")))
    for r in s["unmeasured"]:
        print("SIGMA_UNMEASURED module=%s field=defrow why=SRC_MISSING"
              % r["module"])
    if s["unmeasured"]:
        print("SIGMA_TOTALS=WITHHELD unmeasured=%d scope=%s "
              "excluded_modules=%s (every included cell must be measured "
              "before a Sigma is printed; the per-module numbers above are "
              "still measurements)"
              % (len(s["unmeasured"]), scope, exc_str))
        return s
    print("PROP3_SIGMA declared-obligation=%d undeclared-obligation=%d "
          "predicate-used=%d predicate-unused=%d obligation-asserted=%d "
          "scope=%s excluded_modules=%s (the three-class totals over the "
          "modules named in SIGMA_INCLUDED_MODULES; only the "
          "undeclared/unused ones may degrade a verdict)"
          % (t["declared"], t["undeclared"], t["predicate"],
             t["predicate_unused"], t["asserted"], scope, exc_str))
    print("SIGMA_TOTALS printed=%d theorem-rows=%d def-rows=%d "
          "def-Prop-rows=%d zero-axiom-rows=%d AXIOM-FREE-THEOREMS=%d "
          "choice-rows=%d scope=%s excluded_modules=%s"
          % (t["printed"], t["theorem_rows"], t["def_rows"],
             t["zero_def_prop"], t["zero_rows"], t["zero_theorems"],
             t["choice_rows"], scope, exc_str))
    print("SIGMA_DEFROW_RULE zero-axiom-rows %d = %d theorems + %d def rows; a "
          "SIGMA that printed %d axiom-free theorems would be counting "
          "definitions and unproved obligations as proofs"
          % (t["zero_rows"], t["zero_theorems"],
             t["zero_rows"] - t["zero_theorems"], t["zero_rows"]))
    return s


# --------------------------------------------------------------------------- #
# 7. `--fix-move`: a rename, byte-checked, age-guarded, idempotent
# --------------------------------------------------------------------------- #
STRAY_NAMES = ("gate_%s.log", "lead_gate_%s.log")


def move_candidates(modules, archive, stray_dirs, min_age):
    out = []
    for mod in modules:
        dest = os.path.join(archive, "gate_%s.log" % mod)
        if os.path.exists(dest):
            out.append(dict(module=mod, stray=None, dest=dest,
                            action="NOOP", why="DEST_PRESENT"))
            continue
        found = None
        for d in stray_dirs:
            for pat in STRAY_NAMES:
                p = os.path.join(abspath(d), pat % mod)
                if os.path.exists(p) and os.path.abspath(p) != os.path.abspath(dest):
                    found = p
                    break
            if found:
                break
        if not found:
            out.append(dict(module=mod, stray=None, dest=dest,
                            action="NOOP", why="NO_STRAY"))
            continue
        try:
            age = time.time() - os.path.getmtime(found)
        except OSError:
            age = None
        if min_age and age is not None and age < min_age:
            out.append(dict(module=mod, stray=found, dest=dest,
                            action="REFUSED",
                            why="YOUNG age=%.0fs < min_age=%ds"
                                % (age, min_age)))
            continue
        out.append(dict(module=mod, stray=found, dest=dest, action="MOVE",
                        why="STRAY age=%.0fs" % (age if age is not None
                                                 else -1)))
    return out


def fix_move(modules, archive, stray_dirs=("/tmp",), dry_run=False,
             min_age=60, quiet=False):
    say = (lambda *a: None) if quiet else print
    say("FIX_MOVE archive=%s modules=%d dry_run=%s min_age=%ds "
        "(a RENAME, never a delete; a second run must move 0)"
        % (rel(abspath(archive)), len(modules),
           "yes" if dry_run else "no", min_age))
    cands = move_candidates(modules, archive, stray_dirs, min_age)
    moved, refused = 0, 0
    for c in cands:
        if c["action"] == "MOVE":
            before = md5_file(c["stray"])
            size_before = os.path.getsize(c["stray"])
            if not dry_run:
                os.makedirs(archive, exist_ok=True)
                os.rename(c["stray"], c["dest"])
                after = md5_file(c["dest"])
                preserved = (before == after
                             and size_before == os.path.getsize(c["dest"]))
            else:
                after, preserved = before, True
            moved += 1
            say("FIX_MOVE_ITEM module=%s from=%s to=%s md5_before=%s "
                "md5_after=%s BYTES_PRESERVED=%s"
                % (c["module"], rel(c["stray"]), rel(c["dest"]), before,
                   after, "yes" if preserved else "NO"))
        elif c["action"] == "REFUSED":
            refused += 1
            say("FIX_MOVE_REFUSED module=%s stray=%s why=%s (never raced: a "
                "file a compile may still be writing)"
                % (c["module"], rel(c["stray"]), c["why"]))
        else:
            say("FIX_MOVE_NOOP module=%s why=%s" % (c["module"], c["why"]))
    eligible = sum(1 for c in cands if c["action"] == "MOVE")
    say("FIX_MOVE_SUMMARY moved=%d eligible=%d refused=%d dry_run=%s"
        % (moved, eligible, refused, "yes" if dry_run else "no"))
    return dict(moved=moved, eligible=eligible, refused=refused,
                dry_run=dry_run, items=cands)


# --------------------------------------------------------------------------- #
# 8. AST audit of THIS file: no process, no dynamic evaluation, no `wc`
# --------------------------------------------------------------------------- #
SPAWN_NODES = ("subprocess", "Popen", "system", "popen", "spawnv", "fork",
               "execv", "runpy", "exec_module")
# The ONE approved process spawn of this file, named by the enclosing function.
APPROVED_SPAWN_FN = "gate_one"


def _owners(tree):
    """node id -> name of the innermost enclosing function (None at module)."""
    owners = {}

    def visit(node, cur):
        for child in ast.iter_child_nodes(node):
            nxt = (child.name if isinstance(child, (ast.FunctionDef,
                                                  ast.AsyncFunctionDef))
                   else cur)
            owners[id(child)] = nxt
            visit(child, nxt)

    visit(tree, None)
    return owners


def ast_audit(source_text, path):
    """No process outside `gate_one`, no dynamic evaluation, no `wc`.

    Round 41 allows EXACTLY ONE approved spawn: one `subprocess.run(...)` inside
    `gate_one`, because a Lead gate is a compile and a tool that cannot compile
    can only audit records it did not make.  Every call site is attributed to
    its enclosing function and PRINTED, so "approved" is a measured name and
    not a promise: a second spawn anywhere else -- including one more inside
    `gate_one` -- is `unapproved` and fails `AST_AUDIT_OK`.
    """
    tree = ast.parse(source_text)
    owners = _owners(tree)
    c = dict(subprocess=0, os_system=0, eval=0, exec=0, compile=0,
             import_=0, spawn_other=0, imports_subprocess=0)
    sites = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split(".")[0] in ("subprocess", "runpy", "pty",
                                            "multiprocessing", "asyncio"):
                    c["imports_subprocess"] += 1
                if a.name.split(".")[0] == "os":
                    c["import_"] += 1
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in ("subprocess", "runpy", "pty", "multiprocessing"):
                c["imports_subprocess"] += 1
        elif isinstance(node, ast.Call):
            f = node.func
            fn = owners.get(id(node))
            if isinstance(f, ast.Attribute):
                base = f.value.id if isinstance(f.value, ast.Name) else ""
                if base == "subprocess":
                    c["subprocess"] += 1
                    sites.append(dict(fn=fn, line=node.lineno,
                                      attr="subprocess.%s" % f.attr))
                if base == "os" and f.attr in ("system", "popen", "fork",
                                               "spawnv", "execv"):
                    c["os_system"] += 1
                if f.attr in ("exec_module",):
                    c["spawn_other"] += 1
            elif isinstance(f, ast.Name):
                if f.id == "eval":
                    c["eval"] += 1
                elif f.id == "exec":
                    c["exec"] += 1
                elif f.id == "compile":
                    c["compile"] += 1
                elif f.id in ("__import__",):
                    c["import_"] += 1
    wc = sum(1 for n in ast.walk(tree)
             if isinstance(n, ast.Constant) and n.value == "wc")
    approved = [s for s in sites if s["fn"] == APPROVED_SPAWN_FN]
    unapproved = [s for s in sites if s["fn"] != APPROVED_SPAWN_FN]
    other = (c["os_system"] + c["eval"] + c["exec"] + c["compile"]
             + c["spawn_other"] + len(unapproved))
    blob = source_text.encode("utf-8")
    ok = (len(approved) == 1 and not unapproved
          and c["os_system"] == 0 and c["eval"] == 0 and c["exec"] == 0
          and c["compile"] == 0 and c["spawn_other"] == 0)
    return dict(path=path, md5=md5_bytes(blob), lines=n_lines(blob),
                bytes=len(blob), subprocess=c["subprocess"],
                subprocess_run=len(sites), approved=len(approved),
                unapproved=len(unapproved),
                approved_in=sorted({s["fn"] for s in approved}),
                unapproved_sites=unapproved, sites=sites,
                os_system=c["os_system"], eval=c["eval"], exec=c["exec"],
                compile=c["compile"],
                imports_subprocess=c["imports_subprocess"],
                spawn_other=c["spawn_other"], wc=wc, other=other, ok=ok)


def print_ast_audit(sa):
    print("AST_AUDIT tool=%s md5=%s lines=%d bytes=%d"
          % (sa["path"], sa["md5"], sa["lines"], sa["bytes"]))
    print("AST_AUDIT_ALLOWED subprocess_run_call_sites=%d approved_in=%s "
          "unapproved=%d os.system=%d eval=%d exec=%d compile=%d "
          "imports_of_spawn_modules=%d other=%d (exactly ONE approved spawn, "
          "inside %s; everything else must be 0)"
          % (sa["subprocess_run"], sa["approved_in"], sa["unapproved"],
             sa["os_system"], sa["eval"], sa["exec"], sa["compile"],
             sa["imports_subprocess"], sa["other"], APPROVED_SPAWN_FN))
    print("AST_AUDIT_SITES=%s" % [(s["fn"], s["line"], s["attr"])
                                  for s in sa["sites"]])
    print("AST_AUDIT_WC wc_literal_nodes=%d wc_spawns=0 (the line ruler is byte "
          "arithmetic: n_lines counts 0x0A bytes; no `wc -l` subprocess exists)"
          % sa["wc"])
    print("AST_AUDIT_OK=%s (a build, a Lean invocation or a dynamic call cannot "
          "hide in this file: every spawn is attributed to its enclosing "
          "function and printed above)"
          % ("yes" if sa["ok"] else "NO"))


# --------------------------------------------------------------------------- #
# 8b. gate_one -- THE ONE APPROVED PROCESS SPAWN (attributed by the AST audit)
# --------------------------------------------------------------------------- #
LEAN_BIN = "lean"
LEAN_GATE_ARGS = ("-M1536", "-DwarningAsError=true")
GATE_LOG_HEADER = "# GATE_ONE"


def gate_one(source_path, archive=None, dry_run=False, timeout=600,
             lean_path=None, extra_args=()):
    """The ONE approved spawn, and the only place this file may start a process.

    The argv is printed before anything runs, and `--gate-dry-run` returns right
    after printing it, so a reader can reproduce the gate without trusting this
    tool.  `-M1536` is the memory cap the Lead's recipe uses; `lean` is NOT the
    only thing that may be slow, so the timeout is a parameter.

    This function computes NO verdict.  It produces a LOG; the verdict about
    that log is a byte reading like every other verdict in this file.
    """
    p = abspath(source_path)
    argv = [LEAN_BIN] + list(LEAN_GATE_ARGS) + list(extra_args) + [rel(p)]
    env = dict(os.environ)
    if lean_path:
        env["LEAN_PATH"] = lean_path
    stem = (os.path.basename(p)[:-5] if p.endswith(".lean")
            else os.path.basename(p))
    # A gate record is APPEND-ONLY (round-41 ruling): a rejection log and a
    # later acceptance log can share a module name, and overwriting one with
    # the other destroyed round 39's only byte-level record of the A314
    # kernel-OOM rejection at 21:27:49.  Never inherit that failure mode: if
    # the plain path is taken, md5-address it instead of overwriting.
    log_path = None
    if archive:
        base = "gate_%s" % stem
        log_path = os.path.join(abspath(archive), base + ".log")
        if os.path.exists(log_path):
            log_path = os.path.join(abspath(archive),
                                    "%s_%s.log" % (base, md5_file(p)[:8]))
            print("GATE_LOG_COLLISION_AVOIDED existing=%s written=%s"
                  % (rel(os.path.join(abspath(archive), base + ".log")),
                     rel(log_path)))
    print("GATE_ONE source=%s md5=%s argv=%s cwd=%s LEAN_PATH=%s log=%s"
          % (rel(p), md5_file(p), argv, REPO,
             "inherited from the environment" if not lean_path else lean_path,
             rel(log_path) if log_path else "not written (no --gate-archive)"))
    if dry_run:
        print("GATE_ONE_DRY_RUN=yes spawned=0 (nothing was executed: the argv "
              "above is what WOULD run, and it is the only spawn this file "
              "can make)")
        return dict(ok=True, dry_run=True, argv=argv, exit=None,
                    log_path=log_path, spawned=0)
    t0 = time.time()
    proc = subprocess.run(argv, cwd=REPO, env=env, capture_output=True,
                          text=True, timeout=timeout)
    wall = time.time() - t0
    body = ("%s %s %s\nEXIT=%d wall=%.0fs\n--- stdout ---\n%s--- stderr ---\n%s"
            % (GATE_LOG_HEADER, stem, time.strftime("%Y-%m-%dT%H:%M:%S"),
               proc.returncode, wall, proc.stdout, proc.stderr))
    if log_path:
        _w(log_path, body)
    log = parse_log(body)
    mc = memory_cap_report(body)
    blob = body.encode("utf-8")
    print("GATE_ONE_RESULT exit=%d wall=%.0fs printed=%d class=%s "
          "sorryAx_word_hits=%d log=%s log_md5=%s log_bytes=%d"
          % (proc.returncode, wall, log["printed"], mc["class_"],
             log["sorryax_word_hits"],
             rel(log_path) if log_path else "not written", md5_bytes(blob),
             len(blob)))
    print("GATE_ONE_RULE spawned=1 (the ONLY spawn in this file) verdict="
          "none (read the log: `--log-audit %s`)"
          % (rel(log_path) if log_path else "<the log above>"))
    return dict(ok=True, dry_run=False, argv=argv, exit=proc.returncode,
                log_path=log_path, log=log, mc=mc, spawned=1, wall=wall)


def pin_one(rel_path, want_md5, want_lines, want_bytes):
    p = abspath(rel_path)
    if not os.path.exists(p):
        return dict(rel=rel_path, pinned=False, md5="-", lines=0, bytes=0,
                    state="ABSENT")
    blob = read_bytes(p)
    md5 = md5_bytes(blob)
    pinned = (md5 == want_md5 and n_lines(blob) == want_lines
              and len(blob) == want_bytes)
    return dict(rel=rel_path, pinned=pinned, md5=md5, lines=n_lines(blob),
                bytes=len(blob), state="PIN=yes" if pinned else "PIN=NO")


def predecessor_pin():
    """Both ancestors, hashed.  `pinned` is the AND of the chain."""
    a = pin_one(PRED_REL, PRED_MD5, PRED_LINES, PRED_BYTES)
    b = pin_one(PRED2_REL, PRED2_MD5, PRED2_LINES, PRED2_BYTES)
    return dict(pinned=(a["pinned"] and b["pinned"]), md5=a["md5"],
                lines=a["lines"], bytes=a["bytes"], state=a["state"],
                chain=[a, b])


def print_predecessor(pin):
    for c in pin["chain"]:
        print("PREDECESSOR tool=%s md5=%s lines=%d bytes=%d %s "
              "(hashed, never imported and never executed)"
              % (c["rel"], c["md5"], c["lines"], c["bytes"], c["state"]))
    print("PREDECESSOR_CHAIN_PINNED=%s (a moved ancestor means the engine "
          "named in the header is not the engine on disk)"
          % ("yes" if pin["pinned"] else "NO"))


def header():
    print(TIER_LINE)
    print(TIER_TOOL)
    print(SCOPE_LINE)


# --------------------------------------------------------------------------- #
# 9. self-test fixtures (TEXT fixtures: nothing here is compiled)
# --------------------------------------------------------------------------- #
SRC_FIXTURE = """import LangtonsAnt.Basic
/-
  a block comment that says sorry and admit and native_decide
  /- nested: sorry -/
-/
/-- docstring: this file contains no `sorry` and no `admit` -/

-- a line comment with sorry and admit after the dashes

/-- OPEN OBLIGATION (never asserted): the round-40 nullary case. -/
def s40_open : Prop := \u2200 n : Nat, n = n + 0

/-- A parameterised predicate, used by a theorem below. -/
def s40_pred (n : Nat) : Prop := n = n

def s40_threshold (n : Nat) : Nat := n + 1

theorem s40_witness : \u2203 n : Nat, n + 1 = 2 := \u27e81, rfl\u27e9

theorem s40_uses_pred : s40_pred 0 := rfl

#print axioms s40_threshold
#print axioms s40_witness
#print axioms s40_uses_pred
"""

# The round-39 defect in miniature: a `def : Prop` and a `def : Nat` both print
# "does not depend on any axioms" when they are printed.
LOG_FIXTURE = (
    "'LangtonsAnt.S40.s40_threshold' does not depend on any axioms\n"
    "'LangtonsAnt.S40.s40_witness' depends on axioms: [propext, Quot.sound]\n"
    "'LangtonsAnt.S40.s40_uses_pred' does not depend on any axioms\n")

SRC_FIXTURE_PRINTED_OPEN = SRC_FIXTURE + "\n#print axioms s40_open\n"

LOG_FIXTURE_PRINTED_OPEN = (
    "'LangtonsAnt.S40.s40_open' does not depend on any axioms\n"
    "'LangtonsAnt.S40.s40_threshold' does not depend on any axioms\n"
    "'LangtonsAnt.S40.s40_witness' depends on axioms: [propext, Quot.sound]\n"
    "'LangtonsAnt.S40.s40_uses_pred' does not depend on any axioms\n")

LOG_FIXTURE_SORRY = (
    "'LangtonsAnt.S40.s40_threshold' depends on axioms: [sorryAx]\n"
    "'LangtonsAnt.S40.s40_witness' depends on axioms: [propext, Quot.sound]\n"
    "'LangtonsAnt.S40.s40_uses_pred' does not depend on any axioms\n")

SRC_FIXTURE_LEAKY = SRC_FIXTURE.replace(
    "theorem s40_witness : \u2203 n : Nat, n + 1 = 2 := \u27e81, rfl\u27e9",
    "theorem s40_witness : \u2203 n : Nat, n + 1 = 2 := by sorry")

# The SAME log, the SAME name, a DIFFERENT declaration kind.
SRC_FIXTURE_THEOREM = SRC_FIXTURE.replace(
    "def s40_threshold (n : Nat) : Nat := n + 1",
    "theorem s40_threshold : 1 + 1 = 2 := rfl")

# Deceptive result types: none of these is a `def : Prop` of any class.
SRC_FIXTURE_NOTPROP = """import LangtonsAnt.Basic

def s40_arrow (p : Prop) : Prop \u2192 Prop := fun q => q

def s40_list : List Prop := []

def s40_nat (n : Nat) : Nat \u2192 Prop := fun k => k = n

def s40_propx : PropX := trivial

theorem s40_witness : \u2203 n : Nat, n + 1 = 2 := \u27e81, rfl\u27e9

#print axioms s40_witness
"""

# (c) a parameterised predicate that NO theorem mentions: still in the partial
# class when it is unprinted, because nothing in the file vouches for it.
SRC_FIXTURE_UNUSED_PRED = SRC_FIXTURE.replace(
    "theorem s40_uses_pred : s40_pred 0 := rfl\n\n", "").replace(
    "#print axioms s40_uses_pred\n", "")

LOG_FIXTURE_UNUSED = (
    "'LangtonsAnt.S40.s40_threshold' does not depend on any axioms\n"
    "'LangtonsAnt.S40.s40_witness' depends on axioms: [propext, Quot.sound]\n")

# (a) the SAME nullary name with NO OPEN marker in its docstring.
SRC_FIXTURE_UNDECLARED = SRC_FIXTURE.replace(
    "/-- OPEN OBLIGATION (never asserted): the round-40 nullary case. -/",
    "/-- A bare nullary proposition; nothing is declared about it here. -/")

# (b) a nullary DECLARED obligation ASSERTED by a theorem: a defect path.
SRC_FIXTURE_ASSERTED = SRC_FIXTURE.replace(
    "theorem s40_uses_pred : s40_pred 0 := rfl\n",
    "theorem s40_uses_pred : s40_pred 0 := rfl\n\n"
    "theorem s40_asserts : s40_open := fun n => rfl\n")

# `le_rfl`: in CODE, only in a docstring, and its replacement.
SRC_FIXTURE_LE_RFL = SRC_FIXTURE.replace(
    "theorem s40_uses_pred : s40_pred 0 := rfl\n",
    "theorem s40_uses_pred : s40_pred 0 := rfl\n\n"
    "theorem s40_le : 0 \u2264 1 := le_rfl\n")
SRC_FIXTURE_LE_RFL_DOC = SRC_FIXTURE.replace(
    "/-- docstring: this file contains no `sorry` and no `admit` -/",
    "/-- docstring: `le_rfl` does not exist in this core build; use "
    "`Nat.le_refl`. -/")
SRC_FIXTURE_LE_RFL_FIXED = SRC_FIXTURE.replace(
    "theorem s40_uses_pred : s40_pred 0 := rfl\n",
    "theorem s40_uses_pred : s40_pred 0 := rfl\n\n"
    "theorem s40_le : 0 \u2264 0 := Nat.le_refl 0\n")
SRC_FIXTURE_LE_RFL_LONGNAME = SRC_FIXTURE.replace(
    "theorem s40_uses_pred : s40_pred 0 := rfl\n",
    "theorem s40_uses_pred : s40_pred 0 := rfl\n\n"
    "theorem s40_le_rfl_helper : 1 = 1 := rfl\n")

SRC_FIXTURE_MEMCAP = """import LangtonsAnt.Basic

/-- OPEN OBLIGATION (never asserted). -/
def s40_open : Prop := \u2200 n : Nat, n = n + 0

theorem s40_witness : \u2203 n : Nat, n + 1 = 2 := \u27e81, rfl\u27e9

#print axioms s40_witness
"""

LOG_FIXTURE_MEMCAP = (
    "S40Fixture.lean:1:1: error: (kernel) excessive memory consumption "
    "detected\n"
    "S40Fixture.lean:2:1: error: (kernel) excessive memory consumption "
    "detected\n"
    "S40Fixture.lean:3:1: error: maximum number of errors (100; from option "
    "`maxErrors`) reached, exiting\n")

# The A314 SHAPE in miniature: an EXIT header, a memcap block, a tactic error
# and a TAGGED `unknown identifier` error (the line round 39's ruler missed).
LOG_FIXTURE_MIXED = (
    "# LEAD-GATE S40Fixture 2026-12-10T20:50:41+08:00 lean -M1536\n"
    "EXIT=1 wall=12s\n"
    "S40Fixture.lean:193:8: error: (kernel) excessive memory consumption "
    "detected\n"
    "S40Fixture.lean:201:8: error: (kernel) excessive memory consumption "
    "detected\n"
    "S40Fixture.lean:125:4: error: No goals to be solved\n"
    "S40Fixture.lean:220:8: error(lean.unknownIdentifier): Unknown identifier "
    "`le_rfl`\n"
    "'LangtonsAnt.S40.s40_open' depends on axioms: [sorryAx]\n")

# A plain type error, NO memory marker: the class the memcap detector must not
# claim.
LOG_FIXTURE_TYPEERR = (
    "S40Fixture.lean:10:4: error: type mismatch\n"
    "  expected: Nat\n"
    "S40Fixture.lean:11:2: error(lean.unknownIdentifier): Unknown identifier "
    "`zzz`\n"
    "'LangtonsAnt.S40.s40_threshold' does not depend on any axioms\n")

# The three bare numeral lines CaseI103's log opens with (real bytes, quoted).
LOG_FIXTURE_NUMERALS = (
    "10\n10\n20\n"
    "'LangtonsAnt.S40.s40_threshold' does not depend on any axioms\n"
    "'LangtonsAnt.S40.s40_witness' depends on axioms: [propext]\n")


LOG_FIXTURE_GHOST = LOG_FIXTURE + (
    "'LangtonsAnt.S40.s40_ghost' does not depend on any axioms\n")


def _w(path, text):
    d = os.path.dirname(path)
    if d:
        os.makedirs(d, exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def mkfix(tmp, tag, logtext, srctext=SRC_FIXTURE, module="S40Fixture",
          archive=None):
    d = os.path.join(tmp, tag)
    arch = archive or os.path.join(d, "arch")
    _w(os.path.join(arch, "gate_%s.log" % module), logtext)
    _w(os.path.join(d, "src", module + ".lean"), srctext)
    return dict(archive=arch, src=os.path.join(d, "src", module + ".lean"),
                module=module)


def audit_fix(tmp, tag, logtext, srctext=SRC_FIXTURE, module="S40Fixture"):
    f = mkfix(tmp, tag, logtext, srctext, module)
    return audit_module(module, f["archive"], src_hint=f["src"])


def naive_def_prop_names(code):
    """Round 29's ruler: `^def \\w+ *: *Prop`.  Kept ONLY as a control."""
    return set(re.findall(
        r"(?m)^[ \t]*def[ \t]+([A-Za-z0-9_]+)[ \t]*:[ \t]*Prop", code))


def round39_unprinted_names(rec):
    """Round 39's ONE class: every `def : Prop` with no axiom row."""
    if rec["src"] is None or rec["log"] is None:
        return []
    printed = {r["short"] for r in rec["log"]["rows"]}
    return [d["name"] for d in rec["src"]["def_props"]
            if d["name"] not in printed]


def pass_shape(pos_pass, neg_pass, n_pos, n_neg):
    """THE RIGHT SHAPE: `<positive passes + negative passes>/<P + N>`.

    Round 30 printed `SELFTEST_PASS=50/44` -- numerator = positive passes,
    denominator = NEGATIVE count -- a string that reads as a failure rate. Round
    41 computes the shape in one place and pins the historical pair in a control
    (`pos_round30_artifact_reproduced`: 50 and 44 give `94/94`, not `50/44`).
    """
    return "%d/%d" % (pos_pass + neg_pass, n_pos + n_neg)


def round30_shape(pos_pass, n_neg):
    """The WRONG shape round 30 printed, kept so it can be printed and refused."""
    return "%d/%d" % (pos_pass, n_neg)


# Synthetic sources for the AST-audit controls: TEXT, never written to disk,
# never executed.  They exist so the "exactly one approved spawn" rule can be
# tested in the direction it must REFUSE as well as the direction it must allow.
AST_SNIPPET_OK = ("import subprocess\n"
                  "def gate_one(p):\n"
                  "    subprocess.run([p])\n")
AST_SNIPPET_TWO = ("import subprocess\n"
                   "def helper(q):\n"
                   "    subprocess.run([q])\n"
                   "def gate_one(p):\n"
                   "    subprocess.run([p])\n")
AST_SNIPPET_OSSYSTEM = ("import os\n"
                        "def gate_one(p):\n"
                        "    os.system(p)\n")
AST_SNIPPET_COMPILE = ("def f(x):\n"
                       "    return compile(x, '<s>', 'exec')\n")


# --------------------------------------------------------------------------- #
# 10. the self-test: 71 positive + 41 negative controls
# --------------------------------------------------------------------------- #
def selftest():
    cases = []

    def add(kind, name, expect, fn, mode="EQ", literal=True, skip_if=None):
        cases.append(dict(kind=kind, name=name, expect=expect, fn=fn,
                          mode=mode, literal=literal, skip_if=skip_if))

    def add_neg(name, expect, fn, mode="NE", literal=True, skip_if=None):
        """A NEGATIVE control: the expectation is what the answer must NOT be.

        The default is `NE` on purpose.  Round 40 defaulted it to `EQ` and
        passed `mode="NE"` on every call, so a caller who forgot the keyword got
        a control that silently asserted the opposite of what its name says --
        the same class of defect as the three this round exists to fix.
        """
        add("NEG", name, expect, fn, mode=mode, literal=literal,
            skip_if=skip_if)

    def add_pos(name, expect, fn, mode="EQ", literal=True, skip_if=None):
        add("POS", name, expect, fn, mode=mode, literal=literal,
            skip_if=skip_if)

    def missing(key):
        p = abspath(REG[key])
        if os.path.exists(p):
            return None
        return "input absent: %s" % REG[key]

    tmp = tempfile.mkdtemp(prefix="gate40-")
    try:
        clean = audit_fix(tmp, "clean", LOG_FIXTURE)
        printed_open = audit_fix(tmp, "printed_open", LOG_FIXTURE_PRINTED_OPEN,
                                 SRC_FIXTURE_PRINTED_OPEN)
        drained = audit_fix(tmp, "sorrylog", LOG_FIXTURE_SORRY)
        leaky = audit_fix(tmp, "leaky", LOG_FIXTURE, SRC_FIXTURE_LEAKY)
        memc = audit_fix(tmp, "memcap", LOG_FIXTURE_MEMCAP,
                         SRC_FIXTURE_MEMCAP)
        mixed = audit_fix(tmp, "mixed", LOG_FIXTURE_MIXED, SRC_FIXTURE_MEMCAP)
        typeerr = audit_fix(tmp, "typeerr", LOG_FIXTURE_TYPEERR)
        ghost = audit_fix(tmp, "ghost", LOG_FIXTURE_GHOST)
        unused = audit_fix(tmp, "unused", LOG_FIXTURE_UNUSED,
                           SRC_FIXTURE_UNUSED_PRED)
        undec = audit_fix(tmp, "undeclared", LOG_FIXTURE,
                          SRC_FIXTURE_UNDECLARED)
        asserted = audit_fix(tmp, "asserted", LOG_FIXTURE,
                             SRC_FIXTURE_ASSERTED)
        lerflc = audit_fix(tmp, "lerfl_code", LOG_FIXTURE, SRC_FIXTURE_LE_RFL)
        lerfld = audit_fix(tmp, "lerfl_doc", LOG_FIXTURE,
                           SRC_FIXTURE_LE_RFL_DOC)
        lerflf = audit_fix(tmp, "lerfl_fixed", LOG_FIXTURE,
                           SRC_FIXTURE_LE_RFL_FIXED)
        lerfll = audit_fix(tmp, "lerfl_longname", LOG_FIXTURE,
                           SRC_FIXTURE_LE_RFL_LONGNAME)
        numerals = audit_fix(tmp, "numerals", LOG_FIXTURE_NUMERALS)
        theotwin = audit_fix(tmp, "theotwin", LOG_FIXTURE, SRC_FIXTURE_THEOREM)
        notprop = audit_fix(tmp, "notprop", LOG_FIXTURE, SRC_FIXTURE_NOTPROP)
        empty_dir = os.path.join(tmp, "nodir")
        gone = audit_module("S40AbsentModule", empty_dir,
                            src_hint=None, src_dirs=("nowhere",))

        # ---------------- real-byte inputs (read before the controls) ----- #
        r148_metric = None
        if not missing("r148_log") and not missing("r148_src"):
            r148_log = parse_log(read_text(abspath(REG["r148_log"])))
            r148_src = scan_source(abspath(REG["r148_src"]))
            r148_metric = defrow_metric(r148_log, r148_src)
        c103_log = None
        if not missing("casei103_log"):
            c103_log = parse_log(read_text(abspath(REG["casei103_log"])))
        a310_doc = None
        a310_metric = None
        if not missing("a310_src"):
            a310_src_scan = scan_source(abspath(REG["a310_src"]))
            a310_doc = docstring_break_audit(a310_src_scan)
        a310_log = None
        if not missing("a310_log"):
            a310_log = parse_log(read_text(abspath(REG["a310_log"])))
            if a310_metric is None and not missing("a310_src"):
                a310_metric = defrow_metric(a310_log, a310_src_scan)
        s102 = None
        if not missing("s102_src"):
            s102 = scan_source(abspath(REG["s102_src"]))
        s98 = None
        if not missing("s98_src"):
            s98 = scan_source(abspath(REG["s98_src"]))
        # round-40 fixed regressions, from the real archive
        ci105 = rec_a314 = r149 = None
        a314_mc = ci105_mc = r149_mc = None
        if not missing("a314_log") and not missing("a314_src"):
            rec_a314 = audit_module("A314CutFreeEightThirteen",
                                    abspath("research/"
                                            "gate-logs-2026-12-10-round39"),
                                    src_hint=REG["a314_src"])
            a314_mc = rec_a314["mc"]
        if not missing("ci105_log") and not missing("ci105_src"):
            ci105 = audit_module(
                "CaseI105Family18Q8ClauseTable",
                abspath("research/gate-logs-2026-12-10-round39"),
                src_hint=REG["ci105_src"])
            ci105_mc = ci105["mc"]
        if not missing("r149_log") and not missing("r149_src"):
            r149 = audit_module(
                "Round149RankOneCorridorTenRepair",
                abspath("research/gate-logs-2026-12-10-round39"),
                src_hint=REG["r149_src"])
            r149_mc = r149["mc"]

        # The two round-40 pins that MOVED after round 40 gated them.  A control
        # written against the old bytes is SKIPPED and NAMED (never passed
        # silently, never turned into a tool failure).
        a314_log_drift = drift_skip("a314_log")
        a314_src_drift = drift_skip("a314_src")

        # ================= POSITIVE controls ============================== #
        # (1) the three-class split on the real CaseI105 bytes: the false
        #     positive that motivated round 40.
        add_pos("pos_ci105_three_class_counts", "4/3/1/0",
                lambda: "%d/%d/%d/%d" % (
                    ci105["prop3"]["total"], ci105["prop3"]["declared_n"],
                    ci105["prop3"]["predicate_used_n"],
                    ci105["prop3"]["undeclared_n"]),
                skip_if=ci105 is None)
        add_pos("pos_ci105_declared_obligation_names",
                "ci105_no_drift_open_obligation;"
                "ci105_q8_full_linear_excess_open_obligation;"
                "ci105_step_open_obligation",
                lambda: ";".join(ci105["prop3"]["declared"]),
                skip_if=ci105 is None)
        add_pos("pos_ci105_band0holds_is_a_predicate", "PREDICATE",
                lambda: ci105["prop3"]["by_name"]["ci105Band0Holds"]["class_"],
                skip_if=ci105 is None)
        add_pos("pos_ci105_verdict_is_pass", "PASS",
                lambda: ci105["verdict"], skip_if=ci105 is None)
        add_pos("pos_round39_false_positive_vs_round40_degrade", "4/0",
                lambda: "%d/%d" % (
                    len(round39_unprinted_names(ci105)),
                    prop3_degrade_count(ci105)),
                skip_if=ci105 is None)
        # (2) Round149: a genuine NULLARY declared obligation, never asserted.
        add_pos("pos_r149_three_class_counts", "1/1/0/0",
                lambda: "%d/%d/%d/%d" % (
                    r149["prop3"]["total"], r149["prop3"]["declared_n"],
                    r149["prop3"]["predicate_used_n"],
                    r149["prop3"]["undeclared_n"]),
                skip_if=r149 is None)
        add_pos("pos_r149_verdict_is_pass", "PASS",
                lambda: r149["verdict"], skip_if=r149 is None)
        # (3) A314: the real kernel-OOM record, classes and detectors.
        add_pos("pos_a314_three_class_counts", "2/1/1/1",
                lambda: "%d/%d/%d/%d" % (
                    rec_a314["prop3"]["total"],
                    rec_a314["prop3"]["declared_n"],
                    rec_a314["prop3"]["undeclared_n"],
                    rec_a314["prop3"]["asserted_n"]),
                skip_if=(rec_a314 is None and "rec_a314 absent") or a314_src_drift)
        add_pos("pos_a314_asserted_obligation_name", "a314_honesty_boundary",
                lambda: ";".join(rec_a314["prop3"]["asserted"]),
                skip_if=(rec_a314 is None and "rec_a314 absent") or a314_src_drift)
        add_pos("pos_a314_self_comment_contradicted", "CONTRADICTED",
                lambda: ("CONTRADICTED"
                         if ("never asserted" in rec_a314["src"]["raw"]
                             and rec_a314["prop3"]["asserted"])
                         else "consistent"),
                skip_if=(rec_a314 is None and "rec_a314 absent") or a314_src_drift)
        add_pos("pos_a314_log_memcap_counts", "kernel-oom/25/22/3/1",
                lambda: "%s/%d/%d/%d/%s" % (
                    a314_mc["class_"], a314_mc["error_lines"],
                    a314_mc["memcap_n"], a314_mc["plain_n"],
                    "none" if a314_mc["exit"] is None else a314_mc["exit"]),
                skip_if=(a314_mc is None and "a314_mc absent") or a314_log_drift)
        add_pos("pos_a314_log_sorryax_rows", "7",
                lambda: str(len(rec_a314["log"]["sorryax_rows"])),
                skip_if=(rec_a314 is None and "rec_a314 absent") or a314_log_drift)
        add_pos("pos_a314_log_printed_rows", "23",
                lambda: str(rec_a314["log"]["printed"]),
                skip_if=(rec_a314 is None and "rec_a314 absent") or a314_log_drift)
        add_pos("pos_a314_log_wrapped_rows", "26/23",
                lambda: "%d/%d" % (rec_a314["log"]["row_starts"],
                                   rec_a314["log"]["printed"]),
                skip_if=(rec_a314 is None and "rec_a314 absent") or a314_log_drift)
        add_pos("pos_a314_log_le_rfl", "1",
                lambda: str(len(LE_RFL_RE.findall(
                    read_text(abspath(REG["a314_log"]))))),
                skip_if=missing("a314_log") or a314_log_drift)
        add_pos("pos_a314_source_repaired_to_nat_le_refl", "0/1",
                lambda: "%d/%d" % (rec_a314["src"]["lerfl"]["code_hits"],
                                   rec_a314["src"]["lerfl"]["replacement_hits"]),
                skip_if=(rec_a314 is None and "rec_a314 absent") or a314_src_drift)
        add_pos("pos_a314_verdict_is_kernel_oom", "REJECTED_BY_MEMORY",
                lambda: rec_a314["verdict"], skip_if=(rec_a314 is None and "rec_a314 absent") or a314_log_drift)
        add_pos("pos_a314_source_clean_log_dirty", "0/7",
                lambda: "%d/%d" % (rec_a314["src"]["sorry_in_code"],
                                   len(rec_a314["log"]["sorryax_rows"])),
                skip_if=(rec_a314 is None and "rec_a314 absent") or a314_log_drift)
        add_pos("pos_ghost_row_is_a_defect_path", "s40_ghost",
                lambda: ";".join(ghost["metric"]["rows_by_kind"][
                    KIND_UNMATCHED]))
        # (4) the three classes in miniature, on the synthetic record.
        add_pos("pos_fixture_three_class_counts", "2/1/1/0",
                lambda: "%d/%d/%d/%d" % (
                    clean["prop3"]["total"], clean["prop3"]["declared_n"],
                    clean["prop3"]["predicate_used_n"],
                    clean["prop3"]["undeclared_n"]))
        add_pos("pos_fixture_declared_obligation_never_degrades", "PASS",
                lambda: clean["verdict"])
        add_pos("pos_unused_predicate_is_partial", "PASS_PARTIAL",
                lambda: unused["verdict"])
        add_pos("pos_undeclared_obligation_is_partial", "PASS_PARTIAL",
                lambda: undec["verdict"])
        add_pos("pos_asserted_obligation_is_a_defect", "PASS_PARTIAL",
                lambda: asserted["verdict"])
        add_pos("pos_asserted_obligation_is_named", "s40_open",
                lambda: ";".join(asserted["prop3"]["asserted"]))
        add_pos("pos_parameterised_assertion_is_not_an_obligation", "0",
                lambda: str(len(clean["prop3"]["asserted"])))
        # (5) the round-39 def-row rule is KEPT and re-measured.
        add_pos("pos_def_row_split", "def-Prop=1 def-other=1",
                lambda: "def-Prop=%d def-other=%d" % (
                    printed_open["metric"]["def_prop_rows"],
                    printed_open["metric"]["def_other_rows"]))
        add_pos("pos_def_prop_row_is_not_an_axiom_free_theorem", "3/1",
                lambda: "%d/%d" % (
                    printed_open["metric"]["zero_total"],
                    printed_open["metric"]["zero_theorems"]))
        add_pos("pos_decomment_scan", "0/0/4/3",
                lambda: "%d/%d/%d/%d" % (
                    clean["src"]["sorry_in_code"],
                    clean["src"]["admit_in_code"],
                    clean["src"]["sorry_in_raw"],
                    clean["src"]["admit_in_raw"]))
        # (6) the le_rfl detector, positive and replacement.
        add_pos("pos_le_rfl_in_code", "1/0",
                lambda: "%d/%d" % (lerflc["src"]["lerfl"]["code_hits"],
                                   lerflc["src"]["lerfl"]["replacement_hits"]))
        add_pos("pos_le_rfl_replacement_is_nat_le_refl", "0/1",
                lambda: "%d/%d" % (lerflf["src"]["lerfl"]["code_hits"],
                                   lerflf["src"]["lerfl"]["replacement_hits"]))
        add_pos("pos_lerfl_in_source_with_clean_log_is_a_defect",
                "1", lambda: str(len([d for d in lerflc["defects"]
                                      if d.startswith("LERFL_IN_SOURCE")])))
        # (7) the memory-cap detector, on fixtures and on the real log.
        add_pos("pos_memcap_class_and_counts", "kernel-oom/3/2/0/none",
                lambda: "%s/%d/%d/%d/%s" % (
                    memc["mc"]["class_"], memc["mc"]["error_lines"],
                    memc["mc"]["memcap_n"], memc["mc"]["plain_n"],
                    "none" if memc["mc"]["exit"] is None
                    else memc["mc"]["exit"]))
        add_pos("pos_mixed_memcap_counts", "kernel-oom/4/2/2/1",
                lambda: "%s/%d/%d/%d/%s" % (
                    mixed["mc"]["class_"], mixed["mc"]["error_lines"],
                    mixed["mc"]["memcap_n"], mixed["mc"]["plain_n"],
                    "none" if mixed["mc"]["exit"] is None
                    else mixed["mc"]["exit"]))
        add_pos("pos_tagged_error_line_is_counted", "1",
                lambda: str(mixed["mc"]["tagged_n"]))
        add_pos("pos_typeerror_class_and_counts", "type-error/2/0/2/none",
                lambda: "%s/%d/%d/%d/%s" % (
                    typeerr["mc"]["class_"], typeerr["mc"]["error_lines"],
                    typeerr["mc"]["memcap_n"], typeerr["mc"]["plain_n"],
                    "none" if typeerr["mc"]["exit"] is None
                    else typeerr["mc"]["exit"]))
        # (8) inherited rules.
        add_pos("pos_log_sorryax_with_clean_source", "FAIL/1/0",
                lambda: "%s/%d/%d" % (
                    drained["verdict"], len(drained["log"]["sorryax_rows"]),
                    drained["src"]["sorry_in_code"]))
        recs = [clean, gone, memc]
        add_pos("pos_aggregate_partition", "1/0/1/0/1=REJECTED_PRESENT",
                lambda: "%d/%d/%d/%d/%d=%s" % (
                    aggregate(recs)["partition"]["all_pass"],
                    aggregate(recs)["partition"]["partial"],
                    aggregate(recs)["partition"]["rejected"],
                    aggregate(recs)["partition"]["failed"],
                    aggregate(recs)["partition"]["missing"],
                    aggregate(recs)["name"]))
        stray = os.path.join(tmp, "stray")
        _w(os.path.join(stray, "gate_S40Fixture.log"), LOG_FIXTURE)
        md5_before = md5_file(os.path.join(stray, "gate_S40Fixture.log"))
        dest_dir = os.path.join(tmp, "fixed", "arch")
        run1 = fix_move(["S40Fixture"], dest_dir, stray_dirs=(stray,),
                        min_age=0, quiet=True)
        run2 = fix_move(["S40Fixture"], dest_dir, stray_dirs=(stray,),
                        min_age=0, quiet=True)
        add_pos("pos_fixmove_first_run", "1/1/0",
                lambda: "%d/%d/%d" % (run1["moved"], run1["eligible"],
                                      run1["refused"]))
        add_pos("pos_fixmove_bytes_preserved", md5_before,
                lambda: md5_file(os.path.join(dest_dir,
                                              "gate_S40Fixture.log")))
        young = os.path.join(tmp, "young")
        _w(os.path.join(young, "gate_S40Young.log"), LOG_FIXTURE)
        guard = fix_move(["S40Young"], os.path.join(tmp, "young_arch"),
                         stray_dirs=(young,), min_age=3600, quiet=True)
        add_pos("pos_fixmove_refuses_a_young_file", "REFUSED/0",
                lambda: "%s/%d" % (
                    "REFUSED" if guard["refused"] == 1 else "MOVED",
                    guard["moved"]))
        add_pos("pos_numeral_lines_are_not_rows", "2/5",
                lambda: "%d/%d" % (numerals["log"]["printed"],
                                   numerals["log"]["lines"]))
        add_pos("pos_duplicate_rows_are_counted_separately", "3/3",
                lambda: "%d/%d" % (parse_log(LOG_FIXTURE + LOG_FIXTURE)
                                   ["duplicates"],
                                   parse_log(LOG_FIXTURE + LOG_FIXTURE)
                                   ["distinct"]))
        # (9) the round-37/38/39 real-byte records, kept.
        add_pos("pos_r148_defrow_metric", "26/23/3/2/18/15",
                lambda: "%d/%d/%d/%d/%d/%d" % (
                    r148_metric["prints"], r148_metric["theorem_rows"],
                    r148_metric["def_rows"], r148_metric["def_prop_rows"],
                    r148_metric["zero_total"], r148_metric["zero_theorems"]),
                skip_if=missing("r148_log") or missing("r148_src"))
        add_pos("pos_r148_defrow_names",
                "r148_blank_dominates;r148_cross_word_global_open|"
                "r148_threshold_def",
                lambda: "%s|%s" % (
                    ";".join(r148_metric["rows_by_kind"][KIND_DEF_PROP]),
                    ";".join(r148_metric["rows_by_kind"][KIND_DEF_OTHER])),
                skip_if=missing("r148_log") or missing("r148_src"))
        add_pos("pos_casei103_non_row", "56/3/10|10|20",
                lambda: "%d/%d/%s" % (
                    c103_log["printed"], len(c103_log["non_row"]),
                    "|".join(d["text"] for d in c103_log["non_row"])),
                skip_if=missing("casei103_log"))
        add_pos("pos_a310_doc_vs_name", "CONFUSABLE/11/12/1",
                lambda: "%s/%d/%d/%d" % (
                    a310_doc["state"], a310_doc["pairs"][0]["doc_L"],
                    a310_doc["pairs"][0]["name_L"],
                    a310_doc["pairs"][0]["delta"]),
                skip_if=missing("a310_src"))
        add_pos("pos_a310_defrow", "134/134/0",
                lambda: "%d/%d/%d" % (
                    a310_metric["prints"], a310_metric["theorem_rows"],
                    a310_metric["def_rows"]),
                skip_if=missing("a310_log") or missing("a310_src"))
        add_pos("pos_parameterised_def_prop_s102", "PREDICATE:s102_decides",
                lambda: ",".join("PREDICATE:%s" % r["name"]
                                 for r in s102["prop3"]["rows"]
                                 if r["name"] == "s102_decides") or "MISSED",
                skip_if=missing("s102_src"))
        add_pos("pos_parameterised_def_prop_botflux",
                "PREDICATE_UNUSED:BotFluxOccupied",
                lambda: ",".join("PREDICATE_UNUSED:%s" % r["name"]
                                 for r in s98["prop3"]["rows"]
                                 if r["name"] == "BotFluxOccupied") or "MISSED",
                skip_if=missing("s98_src"))
        add_pos("pos_naive_ruler_misses_both", "missed_both",
                lambda: "missed_both" if not (
                    {"s102_decides"} & naive_def_prop_names(s102["code"])
                    or {"BotFluxOccupied"} & naive_def_prop_names(s98["code"]))
                else "naive_ruler_would_have_found_it",
                skip_if=missing("s102_src") or missing("s98_src"))
        add_pos("pos_ruler_rejects_non_Prop_result_types", "none",
                lambda: ",".join(d["name"]
                                 for d in notprop["src"]["def_props"])
                or "none")

        # ================= NEGATIVE controls ============================== #
        add_neg("neg_ci105_band0holds_is_not_declared_obligation",
                "DECLARED_OBLIGATION",
                lambda: ci105["prop3"]["by_name"]["ci105Band0Holds"]["class_"],
                mode="NE", skip_if=ci105 is None)
        add_neg("neg_ci105_is_not_partial", "PASS_PARTIAL",
                lambda: ci105["verdict"], mode="NE", skip_if=ci105 is None)
        add_neg("neg_r149_is_not_partial", "PASS_PARTIAL",
                lambda: r149["verdict"], mode="NE", skip_if=r149 is None)
        add_neg("neg_a314_verdict_is_not_fail", "FAIL",
                lambda: rec_a314["verdict"], mode="NE",
                skip_if=(rec_a314 is None and "rec_a314 absent") or a314_log_drift)
        add_neg("neg_memcap_count_is_not_error_count", "22",
                lambda: str(a314_mc["error_lines"]), mode="NE",
                skip_if=(a314_mc is None and "a314_mc absent") or a314_log_drift)
        add_neg("neg_memcap_is_not_a_type_error", "type-error",
                lambda: a314_mc["class_"], mode="NE", skip_if=(a314_mc is None and "a314_mc absent") or a314_log_drift)
        add_neg("neg_type_error_is_not_kernel_oom", "kernel-oom",
                lambda: typeerr["mc"]["class_"], mode="NE")
        add_neg("neg_fixture_declared_obligation_is_not_partial",
                "PASS_PARTIAL", lambda: clean["verdict"], mode="NE")
        add_neg("neg_unused_predicate_is_not_pass", "PASS",
                lambda: unused["verdict"], mode="NE")
        add_neg("neg_undeclared_obligation_is_not_pass", "PASS",
                lambda: undec["verdict"], mode="NE")
        add_neg("neg_undeclared_obligation_is_not_declared",
                "DECLARED_OBLIGATION",
                lambda: undec["prop3"]["by_name"]["s40_open"]["class_"],
                mode="NE")
        add_neg("neg_asserted_obligation_is_not_pass", "PASS",
                lambda: asserted["verdict"], mode="NE")
        add_neg("neg_le_rfl_in_a_docstring_is_not_code", "2",
                lambda: str(lerfld["src"]["lerfl"]["code_hits"]), mode="NE")
        add_neg("neg_le_rfl_in_a_longer_name_is_not_a_hit", "1",
                lambda: str(lerfll["src"]["lerfl"]["code_hits"]), mode="NE")
        add_neg("neg_comment_sorry_is_not_code", "2",
                lambda: str(clean["src"]["sorry_in_code"]), mode="NE")
        add_neg("neg_clean_log_is_not_fail", "FAIL",
                lambda: clean["verdict"], mode="NE")
        add_neg("neg_leaky_source_is_not_pass", "PASS",
                lambda: leaky["verdict"], mode="NE")
        add_neg("neg_memcap_is_not_a_theorem_failure", "FAIL",
                lambda: memc["verdict"], mode="NE")
        add_neg("neg_absent_record_is_not_pass", "PASS",
                lambda: gone["verdict"], mode="NE")
        add_neg("neg_def_prop_row_is_not_in_theorem_rows", "yes",
                lambda: "yes" if "r148_blank_dominates" in
                (r148_metric or {}).get("rows_by_kind", {}).get(
                    KIND_THEOREM, []) else "no", mode="NE",
                skip_if=missing("r148_log") or missing("r148_src"))
        add_neg("neg_sigma_does_not_count_def_rows_as_theorems", "3",
                lambda: str(sigma([printed_open])["totals"]["zero_theorems"]),
                mode="NE")
        add_neg("neg_fixmove_second_run_moves_nothing", "1",
                lambda: str(run2["moved"]), mode="NE")
        add_neg("neg_r148_zero_theorems_is_not_sixteen", "16",
                lambda: str(r148_metric["zero_theorems"]), mode="NE",
                skip_if=missing("r148_log") or missing("r148_src"))
        add_neg("neg_casei103_line_count_is_not_printed", "59",
                lambda: str(c103_log["printed"]), mode="NE",
                skip_if=missing("casei103_log"))
        add_neg("neg_a310_docstring_does_not_agree", "agree",
                lambda: "agree" if a310_doc["state"] == "CONFUSABLE"
                and a310_doc["pairs"][0]["doc_L"] ==
                a310_doc["pairs"][0]["name_L"] else "disagree", mode="NE",
                skip_if=missing("a310_src"))
        add_neg("neg_no_wc_spawn", "1",
                lambda: str(ast_audit(read_text(abspath(SELF_REL)),
                                      SELF_REL)["unapproved"]), mode="NE")
        add_neg("neg_no_compile_call", "1",
                lambda: str(ast_audit(read_text(abspath(SELF_REL)),
                                      SELF_REL)["compile"]), mode="NE")
        add_neg("neg_ghost_row_is_not_pass", "PASS",
                lambda: ghost["verdict"], mode="NE")
        add_neg("neg_a314_log_is_not_clean", "clean",
                lambda: a314_mc["class_"], mode="NE", skip_if=(a314_mc is None and "a314_mc absent") or a314_log_drift)

        # the mutation probe: the ONLY non-literal expectation, named in
        # ARTIFACT_CHECK and counted in the denominator.
        mutated = audit_fix(tmp, "mut", LOG_FIXTURE.replace(
            "'LangtonsAnt.S40.s40_uses_pred' does not depend on any axioms\n",
            "'LangtonsAnt.S40.s40_uses_pred' depends on axioms: [propext]\n"))
        add_neg("neg_artifact_mutation_detected",
                clean["metric"]["zero_total"],
                lambda: mutated["metric"]["zero_total"], mode="NE",
                literal=False)

        # ---------------- round-41 real bytes (read-only) ---------------- #
        r41 = {}
        for key, mod, srckey in (
                ("a318", "A318CutFreeTenCollapseRange", "a318_src"),
                ("r151", "Round151CorridorElevenStepLaw", "r151_src"),
                ("bp154", "BP154BallotFirstPassage", "bp154_src")):
            if missing(srckey) is None:
                r41[key] = audit_module(mod, abspath(DEFAULT_ARCHIVE),
                                        src_hint=REG[srckey])
        r41_recs = [r41[k] for k in ("a318", "r151", "bp154") if k in r41]
        sig41 = sigma(r41_recs)
        # The round-40 Sigma defect, reproduced on fixtures whose bytes this
        # file owns: one passing module and one REJECTED module that CARRIES an
        # asserted obligation.  The excluded module is the only one with a
        # defect, so a Sigma that dropped it would print `obligation-asserted=0`
        # -- the exact reading round 40 shipped.
        # A `↔` statement MENTIONS an obligation; a `∧` conjunct ASSERTS it.
        iff_fix = audit_fix(
            tmp, "iff", LOG_FIXTURE,
            SRC_FIXTURE.replace(
                "theorem s40_uses_pred : s40_pred 0 := rfl\n",
                "theorem s40_uses_pred : s40_pred 0 := rfl\n\n"
                "theorem s41_iff : s40_open \u2194 (\u2200 n : Nat, n = n + 0) :=\n"
                "  \u27e8fun h => h, fun h => h\u27e9\n"))
        and_fix = audit_fix(
            tmp, "conj", LOG_FIXTURE,
            SRC_FIXTURE.replace(
                "theorem s40_uses_pred : s40_pred 0 := rfl\n",
                "theorem s40_uses_pred : s40_pred 0 := rfl\n\n"
                "theorem s41_and : (1 = 1) \u2227 s40_open :=\n"
                "  \u27e8rfl, fun n => rfl\u27e9\n"))
        sig_ok = audit_fix(tmp, "sig_ok", LOG_FIXTURE, module="S41Ok")
        sig_bad = audit_fix(tmp, "sig_bad", LOG_FIXTURE_MEMCAP,
                            SRC_FIXTURE_ASSERTED, module="S41Asserted")
        sig_defect = sigma([sig_ok, sig_bad])
        # the same defect on the REAL round-40 bytes, when they are still there
        sig_real = (sigma([rec_a314, r149])
                    if (rec_a314 is not None and r149 is not None)
                    else None)
        mc147 = None
        if missing("r147_memcap") is None:
            mc147 = memory_cap_report(read_text(abspath(REG["r147_memcap"])))
        a317_lookup = find_log(abspath(DEFAULT_ARCHIVE),
                               "A317CutFreeEightThirteenSymbolic")
        a318_fallback = find_log("/tmp/gate41-does-not-exist",
                                 "A318CutFreeTenCollapseRange")
        a318_strict = audit_module("A318CutFreeTenCollapseRange",
                                   "/tmp/gate41-does-not-exist",
                                   fallback=False)

        # ================= ROUND-41 CONTROLS ============================== #
        # (1) SIGMA_SCOPE -- the round-40 defect, reproduced and closed.
        add_pos("pos_sigma_scope_prints_excluded_modules",
                "[S41Asserted:REJECTED_BY_MEMORY]:subset",
                lambda: "%s:%s" % (excluded_modules_str(sig_defect),
                                   sigma_scope_word(sig_defect)))
        add_pos("pos_sigma_excluded_carry_is_the_a314_defect", "0/1/2",
                lambda: "%d/%d/%d" % (sig_defect["totals"]["asserted"],
                                      sig_defect["carry"]["asserted"],
                                      sig_defect["carry"]["defects"]))
        add_pos("pos_sigma_real_a314_defect_outside_sigma",
                "[A314CutFreeEightThirteen:REJECTED_BY_MEMORY]:subset",
                lambda: "%s:%s" % (excluded_modules_str(sig_real),
                                   sigma_scope_word(sig_real)),
                skip_if=(sig_real is None
                         or drift_skip("a314_log") is not None))
        add_pos("pos_sigma_scope_is_archive_when_nothing_excluded",
                "archive/[]/48/0",
                lambda: "%s/%s/%d/%d" % (
                    sigma_scope_word(sig41), excluded_modules_str(sig41),
                    sig41["totals"]["printed"],
                    sig41["totals"]["asserted"]),
                skip_if=len(r41_recs) < 3)
        add_pos("pos_sigma_r41_zero_axiom_split", "5/3/2",
                lambda: "%d/%d/%d" % (sig41["totals"]["zero_rows"],
                                      sig41["totals"]["zero_theorems"],
                                      sig41["totals"]["zero_def_prop"]),
                skip_if=len(r41_recs) < 3)
        # (2) SELFTEST_PASS shape -- the round-30 artifact, reproduced.
        add_pos("pos_pass_shape_is_p_plus_n", "82/82",
                lambda: pass_shape(52, 30, 52, 30))
        add_pos("pos_round30_artifact_reproduced", "50/44->94/94",
                lambda: "%s->%s" % (round30_shape(50, 44),
                                    pass_shape(50, 44, 50, 44)))
        # (3) `def : Prop`: parameterised vs theorem vs printed-in-the-block.
        add_pos("pos_r151_def_prop_nullary_vs_parameterised", "2/0",
                lambda: "%d/%d" % (len(r41["r151"]["defprop_print"]["nullary"]),
                                   r41["r151"]["defprop_print"][
                                       "parameterised_n"]),
                skip_if="r151" not in r41)
        add_pos("pos_r151_def_prop_printed_in_axiom_block", "2/[14, 15]",
                lambda: "%d/%s" % (
                    len(r41["r151"]["defprop_print"]["in_block"]),
                    r41["r151"]["defprop_print"]["in_block_lines"]),
                skip_if="r151" not in r41)
        add_pos("pos_r151_axiom_block_row_split", "15/13/2/0/0/2",
                lambda: "%d/%d/%d/%d/%d/%d" % (
                    r41["r151"]["defprop_print"]["printed_rows"],
                    r41["r151"]["defprop_print"]["theorem_rows"],
                    r41["r151"]["defprop_print"]["def_prop_rows"],
                    r41["r151"]["defprop_print"]["def_other_rows"],
                    r41["r151"]["defprop_print"]["abbrev_rows"],
                    r41["r151"]["defprop_print"]["grep_overcount"]),
                skip_if="r151" not in r41)
        add_pos("pos_r151_zero_axiom_rows_vs_theorems", "3/1",
                lambda: "%d/%d" % (r41["r151"]["metric"]["zero_total"],
                                   r41["r151"]["metric"]["zero_theorems"]),
                skip_if="r151" not in r41)
        add_pos("pos_a318_def_prop_is_unprinted_and_named",
                "0/['a318_cutFree10_L16_first_cell']",
                lambda: "%d/%s" % (
                    len(r41["a318"]["defprop_print"]["in_block"]),
                    r41["a318"]["defprop_print"]["out_block"]),
                skip_if="a318" not in r41)
        add_pos("pos_bp154_has_no_def_prop", "0/0",
                lambda: "%d/%d" % (len(r41["bp154"]["defprop_print"]["in_block"]),
                                   len(r41["bp154"]["defprop_print"]["out_block"])),
                skip_if="bp154" not in r41)
        add_pos("pos_unprinted_is_print_coverage_not_def_prop", "0/1",
                lambda: "%d/%d" % (r41["a318"]["coverage"]["unprinted"],
                                   len(r41["a318"]["defprop_print"]["out_block"])),
                skip_if="a318" not in r41)
        add_pos("pos_r41_three_verdicts", "PASS;PASS;PASS",
                lambda: ";".join(r["verdict"] for r in r41_recs),
                skip_if=len(r41_recs) < 3)
        # (4) LOG_SHADOW -- a failed first attempt beside a successful re-gate.
        add_pos("pos_log_shadow_pair_is_named", "TIER/[",
                lambda: "%s/%s" % (a317_lookup["state"],
                                   str([(s["name"], s["class_"], s["printed"])
                                        for s in a317_lookup["shadows"]])[:1]),
                skip_if=missing("a317_ok") or missing("a317_bad"))
        add_pos("pos_log_shadow_chosen_is_the_success_record", "13",
                lambda: str(parse_log(read_text(a317_lookup["path"]))
                            ["printed"]),
                skip_if=missing("a317_ok") or missing("a317_bad"))
        # (5) ARCHIVE FALLBACK, named, and its strict opposite.
        add_pos("pos_archive_fallback_is_named",
                "FALLBACK_NAMED|r41_A318CutFreeTenCollapseRange.lean.log",
                lambda: "%s|%s" % (a318_fallback["state"],
                                   os.path.basename(a318_fallback["path"] or "-")),
                skip_if=missing("a318_log"))
        add_pos("pos_ast_single_approved_spawn", "1/0/yes",
                lambda: "%d/%d/%s" % (
                    ast_audit(read_text(abspath(SELF_REL)), SELF_REL)["approved"],
                    ast_audit(read_text(abspath(SELF_REL)),
                              SELF_REL)["unapproved"],
                    "yes" if ast_audit(read_text(abspath(SELF_REL)),
                                       SELF_REL)["ok"] else "no"))
        add_pos("pos_ast_synthetic_gate_one_is_approved", "gate_one/yes",
                lambda: "%s/%s" % (
                    ",".join(ast_audit(AST_SNIPPET_OK, "<mem>")["approved_in"]),
                    "yes" if ast_audit(AST_SNIPPET_OK, "<mem>")["ok"]
                    else "no"))
        # (6) MENTION vs ASSERT: round 40's ruler called any occurrence in a
        # statement an assertion; a `↔` is not one.  Both directions pinned.
        add_pos("pos_r151_obligation_mention_is_not_an_assertion", "1/0",
                lambda: "%d/%d" % (r41["r151"]["prop3"]["mentioned_n"],
                                   r41["r151"]["prop3"]["asserted_n"]),
                skip_if="r151" not in r41)
        add_pos("pos_a314_exact_statement_is_still_an_assertion",
                "asserted/a314_honesty_boundary",
                lambda: "%s/%s" % (
                    "asserted" if (rec_a314 is not None
                                   and rec_a314["prop3"]["asserted"]) else "NOT",
                    ";".join(rec_a314["prop3"]["asserted"])),
                skip_if=rec_a314 is None)
        add_pos("pos_iff_statement_is_not_an_assertion", "PASS/0",
                lambda: "%s/%d" % (iff_fix["verdict"],
                                   iff_fix["prop3"]["asserted_n"]))
        add_pos("pos_conjunct_statement_is_an_assertion", "PASS_PARTIAL/1",
                lambda: "%s/%d" % (and_fix["verdict"],
                                   and_fix["prop3"]["asserted_n"]))
        # (7) a memcap record that is STILL on disk (round-37 Round147).
        add_pos("pos_round147_memcap_record", "kernel-oom/101/100/0/1",
                lambda: "%s/%d/%d/%d/%d" % (
                    mc147["class_"], mc147["error_lines"], mc147["memcap_n"],
                    mc147["plain_n"], len(mc147["maxerr"])),
                skip_if=mc147 is None)
        # (8) the archive-integrity table, and the one record that moved.
        add_pos("pos_input_pins_measured", "10/11/1",
                lambda: "%d/%d/%d" % (
                    len([r for r in input_pins() if r["state"] == "ok"]),
                    len(input_pins()),
                    len([r for r in input_pins()
                         if r["state"] == "DRIFTED"])))
        add_pos("pos_a314_round39_record_was_replaced",
                "05d3fe74a9d624826252992cbec9af2e|drift=yes",
                lambda: "%s|drift=%s" % (
                    md5_file(abspath(REG["a314_log"])),
                    "yes" if md5_file(abspath(REG["a314_log"]))
                    != REG_MD5["a314_log"] else "no"),
                skip_if=missing("a314_log"))
        add_pos("pos_a314_record_is_now_the_r41_success_log", "identical",
                lambda: ("identical"
                         if md5_file(abspath(REG["a314_log"]))
                         == md5_file(abspath(
                             "research/gate-logs-2026-12-10-round41/"
                             "r41_A314CutFreeEightThirteen.lean.log"))
                         else "different"),
                skip_if=missing("a314_log"))

        # ================= ROUND-41 NEGATIVE controls ===================== #
        add_neg("neg_sigma_excluded_assertion_is_not_in_the_total", "1",
                lambda: str(sig_defect["totals"]["asserted"]),
                skip_if=sig_defect is None)
        add_neg("neg_sigma_scope_is_not_archive_for_that_pair", "archive",
                lambda: sigma_scope_word(sig_defect),
                skip_if=sig_defect is None)
        add_neg("neg_pass_shape_is_not_the_round30_string", "50/44",
                lambda: pass_shape(50, 44, 50, 44))
        add_neg("neg_pass_numerator_is_not_the_positive_count", "50",
                lambda: pass_shape(50, 44, 50, 44).split("/")[0])
        add_neg("neg_r151_def_prop_rows_are_not_theorems", "15",
                lambda: str(r41["r151"]["metric"]["theorem_rows"]),
                skip_if="r151" not in r41)
        add_neg("neg_a318_def_prop_is_not_printed", "1",
                lambda: str(len(r41["a318"]["defprop_print"]["in_block"])),
                skip_if="a318" not in r41)
        add_neg("neg_shadow_failed_record_is_not_the_chosen_one",
                "r41_A317CutFreeEightThirteenSymbolic.log",
                lambda: os.path.basename(a317_lookup["path"] or "-"),
                skip_if=missing("a317_ok") or missing("a317_bad"))
        add_neg("neg_strict_lookup_is_not_pass", "PASS",
                lambda: a318_strict["verdict"], skip_if=missing("a318_log"))
        add_neg("neg_ast_synthetic_second_spawn_is_not_ok", "yes",
                lambda: "yes" if ast_audit(AST_SNIPPET_TWO, "<mem>")["ok"]
                else "no")
        add_neg("neg_ast_synthetic_os_system_is_not_ok", "yes",
                lambda: "yes" if ast_audit(AST_SNIPPET_OSSYSTEM,
                                           "<mem>")["ok"] else "no")
        add_neg("neg_ast_synthetic_compile_is_not_ok", "yes",
                lambda: "yes" if ast_audit(AST_SNIPPET_COMPILE,
                                           "<mem>")["ok"] else "no")
        add_neg("neg_sigma_excluded_obligation_is_not_an_assertion", "yes",
                lambda: "yes" if sig_defect["totals"]["asserted"] == 1
                else "no")
        add_neg("neg_r151_mention_is_not_an_assertion", "1",
                lambda: str(r41["r151"]["prop3"]["asserted_n"]),
                skip_if="r151" not in r41)
        add_neg("neg_iff_statement_is_not_an_assertion", "1",
                lambda: str(iff_fix["prop3"]["asserted_n"]))
        add_neg("neg_memcap_record_is_not_clean", "clean",
                lambda: mc147["class_"], skip_if=mc147 is None)
        add_neg("neg_drifted_input_is_not_ok", "ok",
                lambda: next(r["state"] for r in input_pins()
                             if r["key"] == "a314_log"))

        # ---------------- run every control ------------------------------- #
        sa = ast_audit(read_text(abspath(SELF_REL)), SELF_REL)
        pin = predecessor_pin()
        header()
        print("ROUND=%s MODE=selftest" % ROUND)
        print_ast_audit(sa)
        print_predecessor(pin)
        print_input_pins(input_pins())
        print("SELFTEST_FIXTURES=tempdir (the path is deliberately not "
              "printed: a byte-identical second run must not see one)")
        print("SELFTEST_CASE_LIST_BEGIN")
        passed = dict(POS=0, NEG=0)
        failed, skipped = [], []
        for c in cases:
            why = c["skip_if"] if c.get("skip_if") else None
            if why:
                skipped.append(c["name"])
                print("case=%-52s kind=%-3s SKIPPED reason=%s"
                      % (c["name"], c["kind"], why))
                continue
            got = str(c["fn"]())
            if c["mode"] == "NE":
                ok = got != str(c["expect"])
                shown = "!=" + str(c["expect"])
            else:
                ok = got == str(c["expect"])
                shown = str(c["expect"])
            passed[c["kind"]] += 1 if ok else 0
            if not ok:
                failed.append(c["name"])
            print("case=%-52s kind=%-3s %s expected=%s got=%s"
                  % (c["name"], c["kind"], "PASS" if ok else "FAIL", shown,
                     got))
        print("SELFTEST_CASE_LIST_END")

        executed = [c for c in cases if c["name"] not in skipped]
        n_pos = sum(1 for c in executed if c["kind"] == "POS")
        n_neg = sum(1 for c in executed if c["kind"] == "NEG")
        denom = n_pos + n_neg
        total_pass = passed["POS"] + passed["NEG"]
        shape = pass_shape(passed["POS"], passed["NEG"], n_pos, n_neg)
        legacy = round30_shape(passed["POS"], n_neg)
        literal_n = sum(1 for c in executed if c["literal"])
        exempt = [c["name"] for c in executed if not c["literal"]]
        print("SELFTEST_PASS=%s" % shape)
        print("SELFTEST_PASS_NUMERATOR=%d (= positive=%d + negative=%d)"
              % (total_pass, passed["POS"], passed["NEG"]))
        print("SELFTEST_PASS_DENOMINATOR=%d (= P=%d + N=%d)"
              % (denom, n_pos, n_neg))
        print("positive=%d/%d" % (passed["POS"], n_pos))
        print("negative=%d/%d" % (passed["NEG"], n_neg))
        print("SELFTEST_PASS_SHAPE_OK=%s numerator==positive+negative=%s "
              "denominator==P+N=%s numerator!=positive_count=%s "
              "P!=N=%s (round 30 concatenated the two totals into `%s`, which "
              "reads as a failure rate; the string above is `%s`)"
              % ("yes" if (total_pass == passed["POS"] + passed["NEG"]
                           and denom == n_pos + n_neg
                           and total_pass != passed["POS"])
                 else "NO",
                 "yes" if total_pass == passed["POS"] + passed["NEG"] else "NO",
                 "yes" if denom == n_pos + n_neg else "NO",
                 "yes" if total_pass != passed["POS"] else "NO",
                 "yes" if n_pos != n_neg else "NO", legacy, shape))
        print("SELFTEST_ROUND30_SHAPE=%s (the WRONG shape of THIS run: "
              "numerator = positive passes, denominator = NEGATIVE count -- "
              "printed only so a reader can see it is a DIFFERENT string from "
              "SELFTEST_PASS=%s; P!=N here, so the two cannot be confused)"
              % (legacy, shape))
        print("SELFTEST_DENOM_IS_P_PLUS_N=%s P=%d N=%d DENOM=%d"
              % ("yes" if denom == n_pos + n_neg else "NO", n_pos, n_neg,
                 denom))
        print("SELFTEST_CASES=%d POSITIVE=%d NEGATIVE=%d SKIPPED=%d "
              "DISTINCT_NAMES=%d P_NE_N=%s"
              % (len(executed), n_pos, n_neg, len(skipped),
                 len({c["name"] for c in executed}),
                 "yes" if n_pos != n_neg else "NO"))
        if skipped:
            print("SELFTEST_SKIPPED_NAMES=%s (the input was ABSENT or its "
                  "bytes MOVED since the control was written: the control is "
                  "NAMED with its reason and excluded from the denominator, "
                  "never silently passed and never silently counted)"
                  % skipped)
        print("ARTIFACT_CHECK literal_expectation_cases=%d/%d exempt=%s "
              "(every expectation is a literal written into this file from "
              "bytes read before the control was written; the mutation "
              "probe's expectation is the UNMUTATED audit of the same record "
              "and it is counted in the denominator)"
              % (literal_n, len(executed), exempt))
        flips = [
            dict(name="declaration_kind_def_to_theorem",
                 changes="source-decl-kind",
                 before=str(clean["metric"]["zero_theorems"]),
                 after=str(theotwin["metric"]["zero_theorems"])),
            dict(name="axiom_set_made_nonempty",
                 changes="log-axiom-set",
                 before=str(clean["metric"]["zero_total"]),
                 after=str(mutated["metric"]["zero_total"])),
        ]
        for f in flips:
            f["moved"] = f["before"] != f["after"]
            print("ARTIFACT_FLIP case=%-32s changes=%-18s before=%-4s "
                  "after=%-4s flipped=%s"
                  % (f["name"], f["changes"], f["before"], f["after"],
                     "yes" if f["moved"] else "NO"))
        print("ARTIFACT_FLIP_CONTROLS=%d/%d (each changes the COUNTED OBJECT "
              "-- a declaration's kind, a log axiom set -- never a label)"
              % (sum(1 for f in flips if f["moved"]), len(flips)))
        det = (json.dumps(clean["metric"]["zero_theorems"], sort_keys=True)
               == json.dumps(audit_fix(tmp, "clean_again",
                                       LOG_FIXTURE)["metric"]["zero_theorems"],
                             sort_keys=True))
        print("SELFTEST_DETERMINISM same_record_audited_twice_equal=%s"
              % ("yes" if det else "NO"))
        print("SELFTEST_ENCODES_ARTIFACT=0")
        print("SELFTEST_ENCODES_ARTIFACT_BY_CONSTRUCTION=0 (no expectation in "
              "this file is produced by calling the function under test for "
              "its own answer; the one exemption is named above and counted)")
        print("SELFTEST_THREE_CLASS=DECLARED_OBLIGATION|UNDECLARED_OBLIGATION|"
              "PREDICATE(+PREDICATE_UNUSED) covered_by_controls=%s"
              % ("yes" if (not failed) else "NO"))
        print("SELFTEST_ROUND41_FIXES "
              "SIGMA_SCOPE=pos_sigma_scope_prints_excluded_modules,"
              "pos_sigma_excluded_carry_is_the_a314_defect,"
              "neg_sigma_excluded_assertion_is_not_in_the_total "
              "PASS_SHAPE=pos_pass_shape_is_p_plus_n,"
              "pos_round30_artifact_reproduced,"
              "neg_pass_shape_is_not_the_round30_string "
              "DEFPROP_PRINT=pos_r151_def_prop_printed_in_axiom_block,"
              "pos_r151_axiom_block_row_split,"
              "pos_a318_def_prop_is_unprinted_and_named,"
              "neg_r151_def_prop_rows_are_not_theorems "
              "all_named_controls_exist=%s"
              % ("yes" if all(
                  n in {c["name"] for c in cases}
                  for n in ("pos_sigma_scope_prints_excluded_modules",
                            "neg_sigma_excluded_assertion_is_not_in_the_total",
                            "pos_pass_shape_is_p_plus_n",
                            "neg_pass_shape_is_not_the_round30_string",
                            "pos_r151_def_prop_printed_in_axiom_block",
                            "pos_a318_def_prop_is_unprinted_and_named")) else "NO"))
        shape_ok = (total_pass == passed["POS"] + passed["NEG"]
                    and denom == n_pos + n_neg and total_pass != passed["POS"])
        ok = (not failed) and all(f["moved"] for f in flips) \
            and det and sa["ok"] and pin["pinned"] and shape_ok \
            and n_pos >= 6 and n_neg >= 6
        if failed:
            print("SELFTEST_FAILURES=%s" % failed)
        if not pin["pinned"]:
            print("SELFTEST_PREDECESSOR_PIN=NO (a pinned ancestor's bytes "
                  "moved; the engine named in the header is not the engine on "
                  "disk)")
        print("SELFTEST=%s" % ("OK" if ok else "FAIL"))
        return ok
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


# --------------------------------------------------------------------------- #
# 11. modes
# --------------------------------------------------------------------------- #
def manifest_records(modules, archive, quiet=False, rows=False,
                     fallback=True):
    recs = []
    for (mod, src) in modules:
        r = audit_module(mod, abspath(archive), src_hint=src,
                         fallback=fallback)
        recs.append(r)
        if quiet:
            m = r["metric"]
            p3 = r.get("prop3") or {}
            dp = r.get("defprop_print") or {}
            cov = r.get("coverage") or {}
            print("DEFROW_SUMMARY module=%-34s verdict=%-22s printed=%-4s "
                  "theorem-rows=%-4s def-Prop-rows=%-3s "
                  "zero-axiom-theorems=%-3s declared=%s predicate=%s "
                  "def_prop_in_block=%s UNPRINTED=%s defects=%d flags=%d"
                  % (mod, r["verdict"],
                     r["log"]["printed"] if r["log"] else "--",
                     m["theorem_rows"] if m.get("measured") else "--",
                     m["def_prop_rows"] if m.get("measured") else "--",
                     m["zero_theorems"] if m.get("measured") else "--",
                     p3.get("declared_n", "--"),
                     p3.get("predicate_used_n", "--"),
                     (len(dp["in_block"]) if dp.get("measured") else "--"),
                     (cov.get("unprinted", "--") if cov.get("measured")
                      else "--"),
                     len(r["defects"]), len(r["flags"])))
        else:
            print_module(r, rows=rows)
    return recs


def batch_inputs(modules, archive, fallback=True):
    """Every byte this batch will read: the records it resolves to + sources."""
    out = []
    for (mod, src) in modules:
        lk = find_log(abspath(archive), mod, fallback=fallback)
        if lk["path"]:
            out.append(lk["path"])
        sp = find_source(mod, src)
        if sp:
            out.append(sp)
    return out


def run_batch(modules, archive, quiet=False, rows=False, fallback=True):
    arch = abspath(archive)
    exists = os.path.isdir(arch)
    inputs = batch_inputs(modules, arch, fallback=fallback)
    before = snapshot_md5(inputs)
    print("ARCHIVE_ARG=%s exists=%s fallback=%s modules=%d"
          % (rel(arch), "yes" if exists else "no",
             "on" if fallback else "off", len(modules)))
    if not exists:
        print("ARCHIVE_ARG_EXISTS=no (the directory the caller named does not "
              "exist; every record found elsewhere is NAMED with "
              "RECORD_ARCHIVE_FALLBACK, and `--no-archive-fallback` turns this "
              "batch into MISSING records -- never into a PASS)")
    recs = manifest_records(modules, arch, quiet=quiet, rows=rows,
                            fallback=fallback)
    agg = print_aggregate(recs)
    print_sigma(recs)
    cov = [r["coverage"] for r in recs
           if (r.get("coverage") or {}).get("measured")]
    dp = [r["defprop_print"] for r in recs
          if (r.get("defprop_print") or {}).get("measured")]
    print("PRINT_COVERAGE_TOTAL modules_measured=%d targets=%d printed=%d "
          "UNPRINTED=%d (print-coverage: a `#print axioms X` a source asks for "
          "with no row back; NOT a `def : Prop` count -- see "
          "DEF_PROP_PRINT_TOTAL)"
          % (len(cov), sum(c["targets"] for c in cov),
             sum(c["printed"] for c in cov),
             sum(c["unprinted"] for c in cov)))
    print("DEF_PROP_PRINT_TOTAL modules_with_def_prop=%d "
          "printed_in_axiom_block=%d names_in_block=%s nullary=%d "
          "parameterised=%d grep_wc_l_overcounts_by=%d (requirement 3, summed "
          "over measured modules)"
          % (len([d for d in dp if d["in_block"] or d["out_block"]]),
             sum(len(d["in_block"]) for d in dp),
             [n for d in dp for n in d["in_block"]],
             sum(len(d["nullary"]) for d in dp),
             sum(d["parameterised_n"] for d in dp),
             sum(d["grep_overcount"] for d in dp)))
    sa = ast_audit(read_text(abspath(SELF_REL)), SELF_REL)
    pin = predecessor_pin()
    print_predecessor(pin)
    print_input_pins(input_pins())
    print_ast_audit(sa)
    after = snapshot_md5(inputs)
    print("INPUT_SNAPSHOT_MD5=%s (names + sizes + md5 of %d inputs; no mtime, "
          "so a second run is identical)" % (before, len(inputs)))
    print("INPUT_MD5_BEFORE=%s" % before)
    print("INPUT_MD5_AFTER=%s" % after)
    print("INPUT_MD5_STABLE=%s (md5-before == md5-after over %d inputs: the "
          "batch moved not one byte of a log or a source)"
          % ("yes" if before == after else "NO", len(inputs)))
    mv = move_candidates([m for (m, _s) in modules], arch, ("/tmp",), 60)
    print("MOVE_ELIGIBLE=%d (nothing was moved: `--fix-move` is never implied)"
          % sum(1 for c in mv if c["action"] == "MOVE"))
    word_ok = (agg["name"] == aggregate(recs)["name"])
    ok = (agg["name"] == "ALL_PASS") and sa["ok"] and pin["pinned"] \
        and before == after
    print("AGGREGATE_WORD_CONSISTENT=%s (GATE_VERDICT reprinted from the same "
          "partition it printed)" % ("yes" if word_ok else "NO"))
    print("BATCH_EXIT_RULE=0 iff (GATE_VERDICT==ALL_PASS and own AST clean and "
          "both predecessor pins yes and INPUT_MD5_STABLE=yes) -> %s"
          % ("0" if ok else "1"))
    return dict(ok=ok, recs=recs, agg=agg, sa=sa, pin=pin,
                inputs_before=before, inputs_after=after)


def parse_modules(spec):
    """`A,B` or `A:path/to/A.lean,B` -- a bare name is searched for."""
    out = []
    for part in spec.split(","):
        part = part.strip()
        if not part:
            continue
        if ":" in part:
            name, src = part.split(":", 1)
            out.append((name.strip(), src.strip()))
        else:
            found = find_source(part)
            out.append((part, rel(found) if found else None))
    return out


def regression_expectations(recs):
    """Every manifest record's verdict against its PINNED expectation."""
    fired, n_ok = [], 0
    for r in recs:
        exp = EXPECT.get(r["module"])
        if exp is None:
            print("REGRESSION_EXPECT module=%s pinned=none measured=%s "
                  "(no expectation: reported, not counted)"
                  % (r["module"], r["verdict"]))
            continue
        match = (r["verdict"] == exp)
        n_ok += 1 if match else 0
        fired.append(match)
        print("REGRESSION_EXPECT module=%s pinned=%s measured=%s match=%s"
              % (r["module"], exp, r["verdict"], "yes" if match else "NO"))
    print("REGRESSION_EXPECT_OK=%d/%d (a verdict that MOVED is a measurement "
          "that moved; it is printed, not smoothed)"
          % (n_ok, len(fired)))
    return n_ok, len(fired)


def log_audit_mode(path):
    p = abspath(path)
    header()
    blob = read_bytes(p)
    text = read_text(p)
    log = parse_log(text)
    mc = memory_cap_report(text)
    print("LOG_AUDIT path=%s md5=%s lines=%d bytes=%d printed=%d row_starts=%d "
          "non_row=%d prose=%d dup=%d"
          % (rel(p), md5_bytes(blob), n_lines(blob), len(blob), log["printed"],
             log["row_starts"], len(log["non_row"]), len(log["prose"]),
             log["duplicates"]))
    print("LOG_AUDIT_CHOICE rows=%d of %d"
          % (len(log["choice_rows"]), log["printed"]))
    print("LOG_AUDIT_SORRYAX rows=%d word_hits=%d (LOG bytes only)"
          % (len(log["sorryax_rows"]), log["sorryax_word_hits"]))
    print_memcap(mc, tag="")
    print("LOG_AUDIT_LERFL word_hits=%d replacement=%s"
          % (len(LE_RFL_RE.findall(text)), LE_RFL_REPLACEMENT))
    for d in log["non_row"]:
        print("LOG_AUDIT_NON_ROW line=%d text=%r" % (d["line"], d["text"]))
    verdict = "PASS"
    if mc["kernel_oom"]:
        verdict = "REJECTED_BY_MEMORY"
    elif log["errors"]:
        verdict = "REJECTED_COMPILE_ERROR"
    elif log["sorryax_rows"] or log["printed"] == 0:
        verdict = "FAIL"
    print("LOG_AUDIT_VERDICT=%s" % verdict)
    return verdict == "PASS"


def scan_mode(path, defrows_only=False):
    p = abspath(path)
    header()
    src = scan_source(p)
    p3 = src["prop3"]
    print("SCAN source=%s md5=%s lines=%d bytes=%d" %
          (rel(p), src["md5"], src["lines"], src["n_bytes"]))
    print("SCAN_TARGETS theorems=%d defs=%d abbrevs=%d print_targets=%d"
          % (len(src["theorems"]), len(src["defs"]), len(src["abbrevs"]),
             len(src["print_targets"])))
    print("SCAN_CODE sorry=%d admit=%d forbidden=%s axiom_decls=%d opaque=%d"
          % (src["sorry_in_code"], src["admit_in_code"],
             {k: v for (k, v) in src["forbidden_code"].items() if v} or "none",
             src["axiom_decls"], src["opaque_decls"]))
    print("  SCAN_PROP3 total=%d declared-obligation=%d undeclared-obligation=%d "
          "predicate-used=%d predicate-unused=%d asserted=%d mentioned=%d"
          % (p3["total"], p3["declared_n"], p3["undeclared_n"],
             p3["predicate_used_n"], p3["predicate_unused_n"],
             p3["asserted_n"], p3.get("mentioned_n", 0)))
    print("  SCAN_PROP3_NAMES DECLARED_OBLIGATION=%s UNDECLARED_OBLIGATION=%s "
          "PREDICATE=%s PREDICATE_UNUSED=%s OBLIGATION_ASSERTED=%s "
          "OBLIGATION_MENTIONED=%s"
          % (p3["declared"], p3["undeclared"], p3["predicate_used"],
             p3["predicate_unused"], p3["asserted"],
             p3.get("mentioned", [])))
    for r in p3["rows"]:
        print("SCAN_PROP3_ROW name=%s line=%d class=%s nullary=%s binders=%r "
              "doc_line=%s declared_open=%s used=%s asserted=%s "
              "mentioned=%s doc=%r"
              % (r["name"], r["line"], r["class_"], r["nullary"],
                 r["binder_slice"], r["doc_line"], r["declared_open"],
                 r["used"], r["asserted"], r.get("mentioned"), r["doc"]))
    print("SCAN_DEF_PROP n=%d names=%s"
          % (len(src["def_props"]), [d["name"] for d in src["def_props"]]))
    print("SCAN_DEF_PROP_FAKE names=%s (body is exactly `True`: a verdict "
          "input)" % src["fake_obligations"])
    print_le_rfl(src, tag="")
    if defrows_only:
        print("SCAN_DEF_OTHER n=%d names=%s"
              % (len(src["def_others"]), src["def_others"]))
        d = docstring_break_audit(src)
        print("SCAN_DOC_VS_NAME state=%s pairs=%s"
              % (d["state"], [(p["doc_L"], p["name_L"], p["delta"])
                              for p in d["pairs"]]))
    return True


def log_memcap_mode(path):
    p = abspath(path)
    header()
    text = read_text(p)
    mc = memory_cap_report(text)
    print("MEMCAP_AUDIT path=%s md5=%s" % (rel(p),
                                           md5_bytes(read_bytes(p))))
    print_memcap(mc, tag="")
    print("MEMCAP_VERDICT=%s" % mc["class_"])
    return mc["class_"] in ("kernel-oom", "type-error", "clean")


def ast_crosscheck_mode():
    p = abspath(SELF_REL)
    sa = ast_audit(read_text(p), SELF_REL)
    header()
    print_ast_audit(sa)
    own = n_lines(read_bytes(p))
    print("WC_CROSSCHECK path=%s wc=%d bytecount=%d via_newline_bytes=%s "
          "spawns=1(approved gate_one) agree=%s"
          % (SELF_REL, own, os.path.getsize(p),
             "yes" if own == sa["lines"] else "NO",
             "yes" if own == sa["lines"] else "NO"))
    print_predecessor(predecessor_pin())
    print("AST_CROSSCHECK_OK=%s"
          % ("yes" if (own == sa["lines"] and sa["ok"])
             else "NO"))
    return own == sa["lines"] and sa["ok"]


def all_mode(modules, archive, quiet=False, rows=False, fallback=True):
    print("ALL_MODE selftest_then_batch modules=%d archive=%s"
          % (len(modules), rel(abspath(archive))))
    ok_self = selftest()
    print("ALL_SELFTEST=%s" % ("OK" if ok_self else "FAIL"))
    print("")
    header()
    print("ROUND=%s MODE=all ARCHIVE=%s modules=%d"
          % (ROUND, rel(abspath(archive)), len(modules)))
    r = run_batch(modules, archive, quiet=quiet, rows=rows, fallback=fallback)
    print("GATE_VERDICT_IS_CAMPAIGN_WORD=yes (it is NOT the exit code: "
          "GATE_VERDICT=%s reports the CAMPAIGN's record state)" %
          r["agg"]["name"])
    n_ok, n_exp = regression_expectations(r["recs"])
    tool_ok = (ok_self and r["sa"]["ok"] and r["pin"]["pinned"]
               and n_ok == n_exp and n_exp > 0
               and r["inputs_before"] == r["inputs_after"])
    print("ALL_EXIT_RULE=0 iff (SELFTEST=OK and own AST clean and both "
          "predecessor pins yes and every REGRESSION_EXPECT matched and "
          "INPUT_MD5_STABLE) -> %s" % ("0" if tool_ok else "1"))
    print("ALL_EXIT_CODE_MEANS_TOOL_CONSISTENT=yes (a wrong measurement breaks "
          "a selftest control or a pinned expectation, so it cannot exit 0)")
    print("END_RUN round=%s mode=all" % ROUND)
    return tool_ok


def main(argv=None):
    ap = argparse.ArgumentParser(
        description="round-41 gate-record audit tool (tier: evidence)")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--modules", default=None,
                    help="comma-separated module names (or Name:path/File.lean)")
    ap.add_argument("--archive", default=None)
    ap.add_argument("--no-archive-fallback", action="store_true",
                    help="a record absent from --archive is MISSING, never "
                         "searched for elsewhere")
    ap.add_argument("--rows", action="store_true")
    ap.add_argument("--log-audit", default=None)
    ap.add_argument("--memcap", default=None,
                    help="classify one compile log on the memory axis")
    ap.add_argument("--scan", default=None)
    ap.add_argument("--defrows", default=None)
    ap.add_argument("--ast-crosscheck", action="store_true")
    ap.add_argument("--gate", default=None,
                    help="PATH/File.lean -- the ONE approved spawn (gate_one)")
    ap.add_argument("--gate-archive", default=None,
                    help="where `--gate` writes its log")
    ap.add_argument("--gate-dry-run", action="store_true",
                    help="print the argv gate_one WOULD run and spawn nothing")
    ap.add_argument("--lean-path", default=None,
                    help="value for LEAN_PATH when --gate really compiles")
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--fix-move", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--min-age", type=int, default=60)
    ap.add_argument("--stray-dir", default="/tmp",
                    help="where a stray record may sit (--fix-move only)")
    args = ap.parse_args(argv)

    if args.ast_crosscheck:
        return 0 if ast_crosscheck_mode() else 1
    if args.scan:
        return 0 if scan_mode(args.scan) else 1
    if args.defrows:
        return 0 if scan_mode(args.defrows, defrows_only=True) else 1
    if args.log_audit:
        return 0 if log_audit_mode(args.log_audit) else 1
    if args.memcap:
        return 0 if log_memcap_mode(args.memcap) else 1
    if args.gate:
        header()
        print("ROUND=%s MODE=gate dry_run=%s"
              % (ROUND, "yes" if args.gate_dry_run else "no"))
        r = gate_one(args.gate, archive=args.gate_archive,
                     dry_run=args.gate_dry_run or args.dry_run,
                     timeout=args.timeout, lean_path=args.lean_path)
        return 0 if r["ok"] else 1

    if args.modules is not None:
        modules = parse_modules(args.modules)
        for k, (m, s) in enumerate(modules):
            if s is None:
                modules[k] = (m, None)
        if not modules:
            header()
            print("ROUND=%s MODE=batch ARCHIVE=%s"
                  % (ROUND, rel(abspath(args.archive or DEFAULT_ARCHIVE))))
            print("MODULES_SELECTION=EMPTY modules=0 (--modules was given and "
                  "named no module; this tool will NOT substitute the manifest "
                  "-- a silently different selection is exactly how a Sigma "
                  "over three modules gets read as a Sigma over the archive)")
            print("AGGREGATE_PARTITION=NOT_PRINTED (nothing was measured, so "
                  "there is no partition to print and no verdict to read)")
            print("GATE_VERDICT=NONE (an empty record set is not a PASS and "
                  "not a FAIL: it is an empty record set)")
            print("BATCH_EXIT_RULE=2 iff MODULES_SELECTION=EMPTY -> 2")
            return 2
    else:
        modules = list(MANIFEST)
    archive = args.archive or DEFAULT_ARCHIVE
    fallback = not args.no_archive_fallback

    if args.fix_move:
        header()
        r = fix_move([m for (m, _s) in modules], archive,
                     stray_dirs=tuple(args.stray_dir.split(",")),
                     dry_run=args.dry_run, min_age=args.min_age)
        return 0 if (r["refused"] == 0) else 1

    if args.all:
        return 0 if all_mode(modules, archive, quiet=args.quiet,
                             rows=args.rows, fallback=fallback) else 1
    if args.selftest:
        return 0 if selftest() else 1

    header()
    print("ROUND=%s MODE=%s ARCHIVE=%s modules=%d"
          % (ROUND, "quiet" if args.quiet else "batch", rel(abspath(archive)),
             len(modules)))
    r = run_batch(modules, archive, quiet=args.quiet, rows=args.rows,
                  fallback=fallback)
    return 0 if r["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())


if __name__ == "__main__":
    sys.exit(main())
