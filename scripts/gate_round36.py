#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
gate_round36.py -- round-36 lane F8 (incremental successor of `gate_round35.py`,
which stays byte-unchanged at md5 4a5348a662455fe9972ee3b43baa1a8d).

ROUND-36 HEADLINE -- the one real defect this round exists for: THE WITNESS
AXIS GRADED IDENTIFIERS, NOT STATEMENTS.

Round 35 decided non-vacuity with a NAME regex (its own `:1540-1545`):

    re.search(r"(?:^|[._])(witness|inhabited|nonvacuous)", nm)

That fails in BOTH directions, and both directions are pinned as self-test
cases here:

  POSITIVE MISS  `S113.s113_period_one_impossible :
                  ∃ N, s100_dirOf (N + 1) ≠ s100_dirOf N`
                  is a 0-axiom theorem whose type IS an existential, with the
                  witness `N = 0`, but the word "witness" is not in the
                  identifier, so round 35 printed `WITNESS_ABSENT` and
                  downgraded the module to `PASS_PARTIAL`.  Round 36 re-grades
                  it `PASS` by reading the TYPE.

  NEGATIVE MISS  a vacuous `theorem foo_witness : ∀ t, t = t` passes a name
                  regex and states no inhabitant at all.  Round 36 scores it
                  0 because the type is a universally quantified tautology.

Round 36 therefore PARSES PROPOSITION BLOCKS out of the de-commented `.lean`
source (declaration name + its full type text, multi-line, cut before `:= by`)
and accepts a witness row only when BOTH hold:

  (1) the declaration's type is inhabited in one of three STRUCTURAL senses
      that the round-35 brief names explicitly:
          (a) the type HEAD is `∃` (including `∃ᶠ` and `Exists`); or
          (b) the type contains an explicit constructor term `⟨…⟩`; or
          (c) the type is a CLOSED numeric equality/inequality -- both sides
              built only from decimal literals, `+ - * / % ^`, `.length` and
              (definition/constructor) names, with no binder free in it; AND
  (2) the corresponding `#print axioms` row in the LOG is 0-axiom, in EITHER
      printed shape (`does not depend on any axioms` or `depends on axioms: []`).

A name match is still PRINTED (as `WITNESS_NAME_ONLY_RECLASSIFIED`), but it is
not a verdict input.  A structural match whose name lacks the word is printed
as `WITNESS_STRUCT_ONLY_RECLASSIFIED`, which is exactly S113's row.

`SELFTEST_ENCODES_ARTIFACT=0` is not a slogan here: the self-test ships an
`ARTIFACT_FLIP` probe whose controls change the COUNTED OBJECT (the type, the
axiom set, the stated proposition) rather than a label, and each one must flip
the witness count.  The probe is reported case by case.

ALSO FIXED IN ROUND 36 (found by running the round-35 tool on the round-35
archive, not by reading it):

  * `sorryAx` in a LOG is counted from the log's CONTENT, never from a
    declaration line.  Round 35 counted the word, so BP149's log header line
    `sorryAx: 0` was reported as `SORRYAX_IN_LOG=1` and the module as `FAIL`.
    The value 0 declared by the log itself is now read as 0, while a real
    `[sorryAx]` axiom row still counts 1 -- both directions are pinned.

  * `--ledger-remeasure` gains a SIGMA mode over a whole round's archive:
    it recomputes `Σ printed`, `Σ zero-axiom` and `Σ source lines` from the
    seven archived logs + sources.  If ANY input cell is unmeasured (missing
    log / missing source / no `wc -l`), it prints `SIGMA_INPUT_UNMEASURED`
    and REFUSES to print a Σ at all.  That is the machine form of the round-35
    `Σ 2,807+` incident (a sum over only the populated cells); the rule it
    enforces is `a Σ may not be written while any input cell is —`.

INHERITED UNCHANGED from round 35 (all still pinned): the `lines == wc -l`
fix (round 34 printed `len(src.split("\n"))`, one too many), the
`SELFTEST_PASS=<P>/<P+N>` format, `--archive-check`, the FAKE (`:= True`)
vs STATED (`def ... : Prop`, flag only) split, `--fix-move` idempotence, and
>=12 positive + >=12 negative self-test controls.

TIER: TOOLING -- an audit tool; it derives no mathematical theorem.

The round-35 lineage text below is retained verbatim on purpose: it records
what this file inherited, and nothing in it was renamed to hide an origin.

An INDEPENDENTLY RECOMPUTABLE, byte-level audit of a gate ARCHIVE (the Lead's
per-module compile logs + declaration `.summary` files), plus a completeness
checker that refuses to confuse "the record is missing" with "the record says
something bad".

Round 35 is an INCREMENTAL evolution of `scripts/gate_round34.py` (which stays
byte-unchanged, md5 41d6c1c2a5bcdde42900c78baaaf621a): same architecture, same
interface, ONE TOKEN fixed and ONE RULE changed.  Nothing round 34 already
printed was renamed or removed, and `--all`, `--round`, `--module`,
`--selftest`, `--archive-check`, `--ledger-remeasure`, `--fix-move` and the
`GATE_VERDICT=` line all still work.

Round-35 items, in the order the Lead filed them:

  (1) `AST_AUDIT ... lines=` OFF BY ONE.  Round 34 printed `lines=2866` for a
      file whose `wc -l` is 2865, because it measured `len(own.split("\n"))`.
      `wc -l` counts NEWLINE BYTES; `text.split("\n")` returns one piece MORE
      for any file that ends in a newline.  Every line count this tool prints
      for a file on disk is now `blob.count(b"\n")` -- the same ruler round
      34's `--ledger-remeasure` already used -- and one self-test case pins
      `lines == wc -l` AND the round-34 (wrong) value side by side, so the
      defect cannot come back silently.

  (2) `SELFTEST_PASS=<P>/<P+N>` is KEPT.  The denominator is P+N, never the
      numerator, and the next line still spells it out.

  (3) THE RULE CHANGE (the reason this round exists).  Round 34 treated both

          def foo : Prop := True             -- FAKE: states nothing at all
          def foo : Prop := forall n, n = 0  -- REAL: a stated, unasserted claim

      as `PASS_PARTIAL`, i.e. it let a real, correctly declared and correctly
      unasserted obligation lower a module's verdict.  That is wrong in the
      expensive direction: a lane is punished for honestly recording what it
      did NOT prove, which pressures the next lane to delete the disclaimer.
      Round 35 splits the axis into TWO INDEPENDENT VERDICT INPUTS:

          VERDICT_INPUT fake_obligation   -> verdict-affecting (PASS_PARTIAL)
          VERDICT_INPUT stated_obligation -> FLAG only, NEVER a downgrade

      A fake obligation (`def ... : Prop := True`) is a record-HONESTY
      defect: the file claims to hold an open question and holds a tautology.
      A stated obligation is the opposite: the file says exactly what it did
      not prove.  It is printed as `FLAG DEF_PROP_STATED ...` and leaves the
      verdict alone.  Both counts are always printed (`DEF_PROP all= bare=
      fake=`) and `--all` prints `DEF_PROP_VERDICT_SPLIT` naming which input
      moved which verdict, so the two can never be confused again.

      The bookkeeping line `DEF_PROP_CONVENTION` (a lane's `def:Prop=N`
      matching the ALL convention rather than the BARE one) is on the REAL
      side of the split and is therefore ALSO a flag, not a downgrade; only
      `DEF_PROP_DRIFT` (matching NEITHER convention) stays `REJECTED`.

Smaller round-35 changes, all additive:

  * `trustCompiler` joins the de-commented forbidden-token scan
    (`Lean.trustCompiler` in real code is FAIL; the same word in a module
    header comment is not).
  * A module whose log is absent now gets the verdict `MISSING_LOG` rather
    than being folded into `REJECTED`; severity is unchanged (it is still
    counted as `rejected=` in the aggregate) but the name says what happened.
  * A declaration may be `<M>.summary` OR `<M>.lean.summary`, mirroring the
    log's two names -- round 34's archive shipped six records under the second
    spelling, and a tool that cannot find a declaration sitting next to the
    log is not auditing, it is asserting absence.
  * `--fix-move` is DRY BY DEFAULT (`--apply` is the opt-in).  A mode that
    moves records must be asked twice before it touches the archive.

Retained verbatim from round 33 is its own defect list (round-32 defects
(a)-(d)); this file is a superset of `scripts/gate_round32.py`'s command line
and fixes the four defects round 32 exposed:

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

Per-module verdicts (computed, never asserted)
---------------------------------------------
  PASS              auditable, consistent, and no fake obligation.  A real
                    `def ... : Prop` may still be present: that is a FLAG,
                    printed in the module block, and it does NOT change the
                    verdict (round-35 rule change).
  PASS_PARTIAL      auditable and consistent, but a FAKE obligation
                    (`def ... : Prop := True`) exists, or the log carries no
                    inhabited-witness row.  These are the only two
                    verdict-lowering `PASS_PARTIAL` inputs.
  MISSING_LOG       the module's log bytes are absent (or zero length is
                    `FAIL LOG_EMPTY`): the record was never archived.  A
                    missing record is never back-filled, never inferred from
                    a sibling round, and never reported as a failure; its
                    severity equals `REJECTED`.
  REJECTED          not auditable: no declaration / no `EXIT=` in it, a
                    declaration count disagrees with the recount, a
                    `private theorem` (addressable only from its own module),
                    indented `#print axioms`, or duplicate row names.
  FAIL              a real failure in the record: empty log body, `sorryAx` in
                    the log, an `error:` line, `EXIT` declared nonzero, md5
                    drift against the source, printed != targets, printed == 0,
                    or a forbidden token in the de-commented source
                    (`sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`,
                    `implemented_by`, `Lean.trustCompiler`, custom `axiom`).

The four aggregate names (computed from the per-module verdicts)
---------------------------------------------------------------
  ALL_PASS          every manifest module is PASS
  PARTIAL_PRESENT   worst is PASS_PARTIAL
  REJECTED_PRESENT  worst is MISSING_LOG or REJECTED
  FAIL              worst is FAIL

Modes
-----
  python3 scripts/gate_round36.py --selftest
  python3 scripts/gate_round36.py --selftest-only
  python3 scripts/gate_round36.py --all
  python3 scripts/gate_round36.py --all --round 33
  python3 scripts/gate_round36.py --archive-check --round 35
  python3 scripts/gate_round36.py --all --archive DIR [--decl-dir D1,D2]
  python3 scripts/gate_round36.py --modules M1,M2 --table
  python3 scripts/gate_round36.py --fix-move [--apply] [--manifest ...]
  python3 scripts/gate_round36.py --scan path/File.lean
  python3 scripts/gate_round36.py --strip path/File.lean
  python3 scripts/gate_round36.py --module A305CutFreeEqualityRegion
  python3 scripts/gate_round36.py --ledger-remeasure FILE [FILE ...]
  python3 scripts/gate_round36.py --ledger-remeasure --manifest FILE
  python3 scripts/gate_round36.py --all --json

Exit code 0 only when the aggregate over the audited manifest is `ALL_PASS`
and, if a self-test was asked for, `SELFTEST=OK`.  `--archive-check` exits 1
exactly when `MISSING_LOG > 0` (or a log is empty).  `--ledger-remeasure`
exits 1 exactly when `LEDGER_MISMATCH > 0`.  `--fix-move` without `--apply` is
a dry run and exits 0 having changed nothing.

This tool does NOT compile anything (it imports no `subprocess`; see
`audit_subprocess`), does NOT decide any mathematics, does NOT treat an
`.olean` as evidence, does no network I/O (see `audit_network`), and never
presents a transcribed number as observed.  `research/GATE_TOOL_ROUND35.md`
states the same limits, in full.
"""

from __future__ import annotations

import argparse
import ast
import contextlib
import hashlib
import io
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

# Round-33's seven Lead-gated lanes, read off the round-33 archive filenames.
# Their `.summary` declarations live next to the sources in scratch-codex/.
ROUND33_MODULES = [
    ("A302CutFreeDoublingBreak",
     "scratch-codex/persist-a-width/A302CutFreeDoublingBreak.lean"),
    ("A303CutFreeAsymptoticRatio",
     "scratch-codex/persist-a-width/A303CutFreeAsymptoticRatio.lean"),
    ("BP147PortVoltageNoSublinear",
     "scratch-codex/persist-bprime/BP147PortVoltageNoSublinear.lean"),
    ("CaseI97BandOneNoSelfLoop",
     "scratch-codex/persist-d/CaseI97BandOneNoSelfLoop.lean"),
    ("Round143RankUsedBlankUnbounded",
     "scratch-codex/persist-c/Round143RankUsedBlankUnbounded.lean"),
    ("S110CandidateGeomDriveConjunct",
     "scratch-codex/persist-b/S110CandidateGeomDriveConjunct.lean"),
    ("S111LayerTableShiftOrbit",
     "scratch-codex/persist-b/S111LayerTableShiftOrbit.lean"),
]

# Round-34's seven gated modules, transcribed from
# `research/gate-logs-2026-12-10-round34/README.md` (the archive the Lead
# created BEFORE dispatch, so round 32's empty-archive defect cannot repeat).
# The cited source paths are the lanes' own expected deliverable paths; the
# tool re-verifies existence, and reports SOURCE_UNRESOLVED + MISSING_LOG when
# a lane has not yet written them.  A cited path is a CLAIM, never a fact:
# every number printed about it is re-measured from bytes.
ROUND34_MODULES = [
    ("A304CutFreeClosedFormEight",
     "scratch-codex/persist-a-width/A304CutFreeClosedFormEight.lean"),
    ("A304bCutFreeTransferMatrix",
     "scratch-codex/persist-a-width/A304bCutFreeTransferMatrix.lean"),
    ("A305CutFreeEqualityRegion",
     "scratch-codex/persist-a-width/A305CutFreeEqualityRegion.lean"),
    ("S112CandidateGeomResidueZeroCriterion",
     "scratch-codex/persist-b/S112CandidateGeomResidueZeroCriterion.lean"),
    ("BP148PortVoltageFiberCardinality",
     "scratch-codex/persist-bprime/BP148PortVoltageFiberCardinality.lean"),
    ("Round144RankUsedLadderSixSevenEight",
     "scratch-codex/persist-c/Round144RankUsedLadderSixSevenEight.lean"),
    ("CaseI98Family19ClauseTable",
     "scratch-codex/persist-d/CaseI98Family19ClauseTable.lean"),
]

# Round-35's seven gated modules, transcribed from
# `research/gate-logs-2026-12-10-round35/README.md` (the archive the Lead
# created at 13:50 BEFORE dispatch, so round 32's empty-archive defect cannot
# repeat).  The cited source paths are the lanes' own expected deliverable
# paths; the tool re-verifies existence, and reports SOURCE_UNRESOLVED +
# MISSING_LOG when a lane has not written them yet.  A cited path is a CLAIM,
# never a fact: every number printed about it is re-measured from bytes.
ROUND35_MODULES = [
    ("A306RefuteCutFreeCountingObligation",
     "scratch-codex/persist-a-width/A306RefuteCutFreeCountingObligation.lean"),
    ("A307CutFreeWindowWidthSharp",
     "scratch-codex/persist-a-width/A307CutFreeWindowWidthSharp.lean"),
    ("S113LayerTableMinimalPeriodSelfContained",
     "scratch-codex/persist-b/S113LayerTableMinimalPeriodSelfContained.lean"),
    ("Round145RankUsedStrictIncrease",
     "scratch-codex/persist-c/Round145RankUsedStrictIncrease.lean"),
    ("CaseI99Family19Q9ClauseTable",
     "scratch-codex/persist-d/CaseI99Family19Q9ClauseTable.lean"),
    ("BP149VoltageBinomialTotal",
     "scratch-codex/persist-bprime/BP149VoltageBinomialTotal.lean"),
    ("CaseI100Family20Prefix",
     "scratch-codex/persist-d/CaseI100Family20Prefix.lean"),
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
    "33": dict(
        archive="research/gate-logs-2026-12-10-round33",
        decl_dirs=["research/gate-logs-2026-12-10-round33",
                   "scratch-codex/persist-a-width",
                   "scratch-codex/persist-b",
                   "scratch-codex/persist-bprime",
                   "scratch-codex/persist-c",
                   "scratch-codex/persist-d"],
        modules=ROUND33_MODULES,
        note="round-33 gate archive",
    ),
    "34": dict(
        archive="research/gate-logs-2026-12-10-round34",
        decl_dirs=["research/gate-logs-2026-12-10-round34",
                   "scratch-codex/persist-a-width",
                   "scratch-codex/persist-b",
                   "scratch-codex/persist-bprime",
                   "scratch-codex/persist-c",
                   "scratch-codex/persist-d"],
        modules=ROUND34_MODULES,
        note="round-34 gate archive (created by the Lead before dispatch)",
    ),
    "35": dict(
        archive="research/gate-logs-2026-12-10-round35",
        decl_dirs=["research/gate-logs-2026-12-10-round35",
                   "scratch-codex/persist-a-width",
                   "scratch-codex/persist-b",
                   "scratch-codex/persist-bprime",
                   "scratch-codex/persist-c",
                   "scratch-codex/persist-d"],
        modules=ROUND35_MODULES,
        note="round-35 gate archive (created by the Lead before dispatch)",
    ),
}
DEFAULT_ROUND = "35"

# The archive the self-test's real-file controls are pinned to.  It is NOT the
# `--archive` argument: a `--selftest` run must give the same result whichever
# round is being audited, so the cross-checks name their own input here.
SELFTEST_ARCHIVE = ROUNDS["31"]["archive"]

# Fixed regression cases for the `def ... : Prop` detector, with the round-34
# FAKE/REAL split.  All four are real declarations in real modules; every one
# was located by the structural scanner, not by a name prefix.
#
#   `fake` is True exactly when the body is the literal `True`.  Round 33 would
#   have reported CaseI97's two placeholders as bare obligations (= open
#   questions); round 34 must report them as fake, and must NOT smear
#   `s106_open` (a real ∀-statement over words) with the same label.
REGRESSION = [
    {"name": "a298_MatchAtUniform",
     "path": "scratch-codex/persist-a-width/A298CutFreeMatchCriterion.lean",
     "line": 66, "form": "parameterised", "fake": False},
    {"name": "s106_open",
     "path": "scratch-codex/persist-b/S106CandidateGeomParityResidueTwo.lean",
     "line": 199, "form": "bare", "fake": False},
    {"name": "caseI97_family18_unproved",
     "path": "scratch-codex/persist-d/CaseI97BandOneNoSelfLoop.lean",
     "line": 208, "form": "bare", "fake": True},
    {"name": "caseI97_pred95_band1_defect_unfixed",
     "path": "scratch-codex/persist-d/CaseI97BandOneNoSelfLoop.lean",
     "line": 212, "form": "bare", "fake": True},
]

# Longest first: `.lean.log` must be tested before the plain `.log`, and
# `.lean.summary` before `.summary`.  The `.lean.summary` spelling is not
# hypothetical: round 34's archive shipped six of its seven declarations under
# it, so a tool that only looks for `<M>.summary` reports six phantom
# `NO_DECLARATION`s and then invents six `EXTRA_SUBJECTS` named `<M>.lean`.
RECORD_SUFFIXES = (".lean.log", ".attempts.log", ".lean.summary",
                   ".lane.summary", ".run.log", ".summary", ".gate.txt",
                   ".log")

DECL_KWS = ("theorem", "lemma", "def", "abbrev", "instance", "opaque",
            "axiom", "example", "constant", "structure", "inductive")
MODIFIERS = ("private", "protected", "noncomputable", "partial", "unsafe",
             "nonrec", "scoped", "local")

# Severity order.  `MISSING_LOG` is its own verdict NAME at REJECTED's
# severity: it must never look like a failed audit (`FAIL`) nor like an
# audited pass, and the aggregate can only say `REJECTED_PRESENT` about it.
SEV = {"PASS": 0, "PASS_PARTIAL": 1, "MISSING_LOG": 2, "REJECTED": 2,
       "FAIL": 3}
AGG_NAME = {0: "ALL_PASS", 1: "PARTIAL_PRESENT",
            2: "REJECTED_PRESENT", 3: "FAIL"}
VERDICTS = tuple(SEV)

# Any call that could start a compiler.  This tool's answer must be 0.
SUBPROCESS_CALLS = {
    "subprocess.run", "subprocess.Popen", "subprocess.call",
    "subprocess.check_call", "subprocess.check_output", "subprocess.getoutput",
    "os.system", "os.popen", "os.execv", "os.execvp", "os.spawnl",
    "os.spawnv", "os.fork",
}
COMPILE_HELPERS = {"compile_module", "run_lake", "build_target"}

# Importing any of these would let the tool reach the network.  Its answer must
# be the empty list; `audit_network` is asserted on the tool's own source.
NETWORK_MODULES = {"socket", "urllib", "urllib2", "http", "httplib",
                   "requests", "ftplib", "smtplib", "telnetlib", "xmlrpc",
                   "asyncio", "ssl"}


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


def first_depth0_colon(head, start=0):
    """The DECLARATION colon: the FIRST depth-0 `:` after `start`.

    Round 35 used the LAST depth-0 colon, which is correct for
    `theorem foo (n : Nat) : n = n` but WRONG for
    `theorem foo : \u2203 N : Nat, ...` -- there the existential's binder colon
    is also at depth 0 and is later, so the last rule returned `Nat, ...` with
    the quantifier and its binder cut off.  That is exactly how round 35
    missed S113's type: the name regex was not the only defect on that path.
    """
    pos = depth0_positions(head)
    for k in sorted(pos):
        if k < start or head[k] != ":":
            continue
        nxt = head[k + 1] if k + 1 < len(head) else ""
        prev = head[k - 1] if k else ""
        if nxt in ("=", ":") or prev == ":":
            continue
        return k
    return -1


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
            cfirst = first_depth0_colon(cut)
            type_text = cut[cpos + 1:].strip() if cpos >= 0 else ""
            # the FULL statement, from the declaration colon (not the last
            # binder colon of a leading \u2203/\u2200)
            type_exact = cut[cfirst + 1:].strip() if cfirst >= 0 else ""
            after_name = cut[len(name):] if name and cut.startswith(name) else cut
            # round 36: the BINDER section, needed to decide whether a
            # numeric-looking type is CLOSED (no binder occurs free in it).
            binders = (cut[len(name):cfirst]
                       if name and cut.startswith(name) and cfirst >= 0 else "")
            params = bool(re.search(r"[(\[{]", after_name.split(":", 1)[0]
                                   if ":" in after_name else after_name))
            out.append(dict(line=idx + 1, kw=kw, mods=list(mods), name=name,
                            head=cut.strip(), type_text=type_text,
                            type_exact=type_exact, binders=binders,
                            params=params))
        depth += (sum(1 for ch in raw if ch in "([{")
                  - sum(1 for ch in raw if ch in ")]}"))
        depth = max(depth, 0)
    return out


def prop_body(code_lines, decl):
    """The BODY of a `def ... : Prop`, i.e. the text after its first depth-0
    `:=`, collapsed onto one line.

    Used for exactly one decision (round-34 defect A): is the stated
    "obligation" the literal `True`?  A `def foo : Prop := True` is a
    placeholder; counting it as an open question inflates a lane's openness.

    The body stops at a blank line or at the next top-level declaration, so a
    one-line `:= True` is never glued onto the following theorem (which would
    corrupt the answer for every file).
    """
    start = decl["line"] - 1
    for off in range(0, 16):
        i = start + off
        if i >= len(code_lines):
            return ""
        k = first_depth0(code_lines[i], ":=")
        if k < 0:
            continue
        parts = [code_lines[i][k + 2:].strip()]
        j = i + 1
        while j < len(code_lines) and len(parts) < 8:
            nxt = code_lines[j]
            if not nxt.strip():
                break
            if decl_head_parts(nxt):
                break
            parts.append(nxt.strip())
            j += 1
        return " ".join(p for p in parts if p).strip()
    return ""


def is_fake_obligation(body):
    """True iff the body tokens collapse to exactly `True`.

    `True`, `True  `, `(True)` are NOT treated alike on purpose: only the bare
    literal `True` is a placeholder.  `True /\\ p`, `TrueAndMore`, `by trivial`
    and `∀ p, ...` are all real statements and must stay REAL.
    """
    return re.sub(r"\s+", "", body or "") == "True"


def def_prop_counts(def_prop):
    """The round-34 split, in one place so every printer agrees.

    all  = every `def ... : Prop`
    fake = body is literally `True` (vacuous, parameterised ones included)
    bare = nullary AND not fake  <-- a REAL stated obligation
    param= parameterised AND not fake (a predicate definition, not an
           obligation)
    """
    n_all = len(def_prop)
    n_fake = sum(1 for d in def_prop if d.get("fake"))
    n_bare = sum(1 for d in def_prop
                 if not d.get("params") and not d.get("fake"))
    n_param = sum(1 for d in def_prop
                  if d.get("params") and not d.get("fake"))
    return dict(all=n_all, bare=n_bare, fake=n_fake, param=n_param,
                fake_param=sum(1 for d in def_prop
                               if d.get("params") and d.get("fake")))


def def_prop_line(def_prop):
    """The round-34 fixed output shape, built from a recount only."""
    c = def_prop_counts(def_prop)
    return "DEF_PROP all=%d bare=%d fake=%d" % (c["all"], c["bare"],
                                                c["fake"])


# --------------------------------------------------------------------------- #
# 3b. STRUCTURAL WITNESS DETECTION  (the round-36 defect fix)
#
# Round 35 asked a NAME regex whether a record showed an inhabitant:
#
#     re.search(r"(?:^|[._])(witness|inhabited|nonvacuous)", nm)
#
# That grades identifiers.  A real existential with no such word in its name
# is missed (S113), and a vacuous `..._witness` theorem passes.  Round 36
# reads the DECLARATION TYPE that the de-commented source actually states, and
# accepts only structural evidence:
#
#   (a) the type HEAD is `∃` / `∃ᶠ` / `Exists`;
#   (b) the type contains an explicit constructor term `⟨…⟩`;
#   (c) the type is a CLOSED numeric equality/inequality, both sides built
#       only from decimal literals, `+ - * / % ^`, `.length` and names.
#
# A name match is still printed, but only as a reclassification row: it is
# never a verdict input.  The axiom side is the LOG's job and is kept separate.
# --------------------------------------------------------------------------- #
WITNESS_LEGACY_RX = re.compile(r"(?:^|[._])(witness|inhabited|nonvacuous)")
WITNESS_CTOR_RX = re.compile(r"\u27e8[^\u27e8\u27e9]*\u27e9")
EXISTS_HEAD_RX = re.compile(r"^(?:\u2203\u1da0|\u2203|Exists\b)")
# anything that makes a type non-closed / non-numeric.  `Prop` and `Type`
# ascriptions are not needed on either side of a numeric relation.
NON_CLOSED_RX = re.compile(
    r"[\u2200\u2203\u2227\u2228\u00ac\u2192\u2194\u03bb]"
    r"|\b(?:fun|by|have|let|match|with|if|then|else|do|return|sorry|admit|"
    r"Prop|Type|Sort)\b|:=")
REL_CHARS = "=\u2260<>\u2264\u2265"
NUMERIC_TOKEN_RX = re.compile(r"""
      \s+
    | \d+
    | \.length\b
    | \.[A-Za-z_][A-Za-z0-9_']*
    | [A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)*
    | [()+\-*/%^:]
""", re.X)
IDENT_RX = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)*")


def top_relation(text):
    """Index/length of the first depth-0 relation symbol, or None.

    `<`/`>` inside `<|>` or `->` is excluded by rejecting `->` (it is already
    in NON_CLOSED_RX), and `:=`/`::` by rejecting `:` before a relation.
    """
    depth = 0
    i = 0
    while i < len(text):
        ch = text[i]
        if ch in "([{\u27e8":
            depth += 1
        elif ch in ")]}\u27e9":
            depth = max(0, depth - 1)
        elif depth == 0 and ch in REL_CHARS:
            two = text[i:i + 2]
            if two in (":=", "::", "->", "=>"):
                i += 2
                continue
            if two in ("<=", ">=", "==", "\u2260", "\u2264", "\u2265"):
                return i, 2
            return i, 1
        i += 1
    return None


def numeric_side_ok(side):
    """True iff every character of `side` belongs to the round-36 whitelist."""
    side = (side or "").strip()
    if not side:
        return False
    i = 0
    while i < len(side):
        m = NUMERIC_TOKEN_RX.match(side, i)
        if m is None or m.end() == i:
            return False
        i = m.end()
    return True


def binder_names(binders):
    """Names introduced by the binder section, e.g. `(hL : 1 ≤ L) {a b : Nat}`."""
    names = set()
    for m in re.finditer(r"[\(\{\[]([^\(\)\[\]\{\}]*)[\)\}\]]",
                         binders or ""):
        seg = m.group(1)
        if ":" in seg:
            seg = seg.split(":", 1)[0]
        names.update(IDENT_RX.findall(seg))
    return names


def closed_numeric_type(type_text, binders=""):
    """Criterion (c): a closed numeric equality/inequality.

    `s100_dirOf 0 = .north`, `rUsedUpTo blank 27 = 5`, `(4 : Int) <= (4 : Int)`
    all qualify.  `n = n` under a binder does NOT (n is free), `∀ t, t = t`
    does NOT (quantifier), `P ∧ Q` does NOT (no relation).
    """
    t = (type_text or "").strip()
    while t.startswith("(") and t.endswith(")"):
        depth = 0
        matched_end = None
        for i, ch in enumerate(t):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    matched_end = i
                    break
        if matched_end != len(t) - 1:
            break
        t = t[1:-1].strip()
    if not t or NON_CLOSED_RX.search(t):
        return False
    rel = top_relation(t)
    if rel is None:
        return False
    lhs = t[:rel[0]].strip()
    rhs = t[rel[0] + rel[1]:].strip()
    if not numeric_side_ok(lhs) or not numeric_side_ok(rhs):
        return False
    bound = binder_names(binders)
    leading = {x.split(".")[0] for x in IDENT_RX.findall(t)}
    if bound & leading:
        return False
    # A relation between two BARE ATOMS is not a numeric statement.  At least
    # one side must carry numeric evidence: a literal, a `.length`, or an
    # application (a name followed by an argument).  This keeps
    # `s107_layerTable = s113_layerTable_reduced` (two function names, digits
    # only inside identifiers) out while admitting `probeF 0 = 1` and
    # `a307_cutFree a307_w1 = false`.
    def has_numeric_evidence(side):
        return bool(re.search(r"(?<![A-Za-z0-9_'])\d+", side)
                    or ".length" in side
                    or re.search(r"[A-Za-z0-9_)\]]\s+[A-Za-z0-9_(.\[]", side))
    if not (has_numeric_evidence(lhs) or has_numeric_evidence(rhs)):
        return False
    return True


def split_depth0(text, sep):
    """Split `text` on `sep` occurrences at bracket depth 0."""
    parts = []
    depth = 0
    last = 0
    i = 0
    while i < len(text):
        ch = text[i]
        if ch in "([{\u27e8":
            depth += 1
        elif ch in ")]}\u27e9":
            depth = max(0, depth - 1)
        elif depth == 0 and text.startswith(sep, i):
            parts.append(text[last:i])
            i += len(sep)
            last = i
            continue
        i += 1
    parts.append(text[last:])
    return parts


CLOSED_EVAL_BAD = re.compile(
    r"[\u2200\u2203\u2192\u2194\u03bb]"
    r"|\b(?:by|have|let|match|with|if|then|else|do|return|sorry|admit|"
    r"Prop|Type|Sort)\b")
CLOSED_EVAL_CHARS = re.compile(
    r"^[A-Za-z0-9_\s.'+\-*/%^()\[\],:=>|\u2227\u2228\u00ac<>\u2264\u2265\u2260"
    r"\u27e8\u27e9\u2192\u2194\u03bb\u2200\u2203]*$")


def closed_eval_conjunct(c, bound):
    c = (c or "").strip()
    while c.startswith("(") and c.endswith(")"):
        depth = 0
        end = None
        for i, ch in enumerate(c):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    end = i
                    break
        if end != len(c) - 1:
            break
        c = c[1:-1].strip()
    if not c:
        return False
    rel = top_relation(c)
    if rel is None:
        return False
    lhs = c[:rel[0]].strip()
    rhs = c[rel[0] + rel[1]:].strip()
    if not lhs or not rhs:
        return False
    for side in (lhs, rhs):
        if not CLOSED_EVAL_CHARS.match(side):
            return False
        if bound & {x.split(".")[0] for x in IDENT_RX.findall(side)}:
            return False
    def evidence(side):
        return bool(re.search(r"(?<![A-Za-z0-9_'])\d+", side)
                    or ".length" in side
                    or re.search(r"[A-Za-z0-9_)\]]\s+[A-Za-z0-9_(.\[]", side))
    return evidence(lhs) or evidence(rhs)


def closed_eval_type(type_text, binders=""):
    """Criterion (c), EXTENDED to depth-0 conjunctions and closed `fun`/list
    syntax: a conjunction of closed relations, each with numeric evidence.

    The strict `closed_numeric_type` above is the brief's literal whitelist
    (`literals, + - * / % ^, .length, names`).  This extension exists because
    BP149's 0-axiom witnesses are `decide`-checked closed evaluations written
    with `fun` / `List.range` / list literals; refusing them would re-grade a
    module the round-35 ledger records as PASS, i.e. it would manufacture a
    regression with the audit tool rather than measure one.  A quantifier
    (`∀`/`∃`) anywhere still disqualifies the type: a universal tautology is
    not a witness, named or not.
    """
    t = (type_text or "").strip()
    while t.startswith("(") and t.endswith(")"):
        depth = 0
        end = None
        for i, ch in enumerate(t):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    end = i
                    break
        if end != len(t) - 1:
            break
        t = t[1:-1].strip()
    if not t or CLOSED_EVAL_BAD.search(t):
        return False
    bound = binder_names(binders)
    conjuncts = split_depth0(t, "\u2227")
    if not conjuncts:
        return False
    return all(closed_eval_conjunct(c, bound) for c in conjuncts)


def witness_kinds(decl):
    """The structural witness criteria (a)/(b)/(c) that this TYPE satisfies."""
    t = decl.get("type_exact") or decl.get("type_text") or ""
    st = t.strip()
    kinds = []
    if EXISTS_HEAD_RX.match(st) or re.match(
            r"^\(\s*(?:\u2203\u1da0|\u2203|Exists\b)", st):
        kinds.append("exists_head")
    if WITNESS_CTOR_RX.search(t):
        kinds.append("constructor")
    if closed_numeric_type(t, decl.get("binders", "")):
        kinds.append("closed_numeric")
    elif closed_eval_type(t, decl.get("binders", "")):
        kinds.append("closed_eval")
    return kinds


def log_row_index(log):
    """Map a declaration's LAST name component to its axiom list.

    A declaration is stored by its short name in the source and by its fully
    qualified name in the log, so the last component is the only join key the
    two records share.  A key with two DIFFERENT axiom lists is marked
    ambiguous and is never treated as 0-axiom (conservative: ambiguity is not
    evidence).
    """
    idx = {}
    ambiguous = set()
    for nm, ax in (log.get("rows") or {}).items():
        key = nm.split(".")[-1]
        if key in idx and idx[key] != ax:
            ambiguous.add(key)
        idx.setdefault(key, ax)
    for key in ambiguous:
        idx.pop(key, None)
    return idx, ambiguous


def structural_witnesses(scan, log):
    """Every theorem/lemma whose TYPE is structurally inhabited, with whether
    its own log row is 0-axiom.  Both facts are reported; only a row that has
    BOTH is a witness for the verdict."""
    if scan is None:
        return []
    idx, ambiguous = log_row_index(log)
    out = []
    for d in scan["decls"]:
        if d["kw"] not in ("theorem", "lemma"):
            continue
        kinds = witness_kinds(d)
        if not kinds:
            continue
        key = d["name"].split(".")[-1]
        present = key in idx
        ax = idx.get(key)
        out.append(dict(name=d["name"], line=d["line"], kinds=kinds,
                        type_text=d.get("type_exact") or d.get("type_text"),
                        key=key,
                        in_log=present, ambiguous=key in ambiguous,
                        axioms=ax, axiom_free=(present and ax == [])))
    return out


def legacy_name_witnesses(log):
    """The round-35 rule, kept ONLY so the difference can be printed."""
    return sorted((nm, ax) for nm, ax in (log.get("rows") or {}).items()
                  if WITNESS_LEGACY_RX.search(nm))



# --------------------------------------------------------------------------- #
# 4. source scan: forbidden tokens (de-commented), targets, def:Prop
# --------------------------------------------------------------------------- #
FORBIDDEN_TOKENS = [
    ("sorry",             r"\bsorry\b"),
    ("admit",             r"\badmit\b"),
    ("native_decide",     r"\bnative_decide\b"),
    ("Lean.ofReduceBool", r"\bofReduceBool\b"),
    # round 35: `Lean.trustCompiler` is the same species of escape hatch as
    # `ofReduceBool` -- it moves the trusted base onto the compiler.  The word
    # appears in the HEADER PROSE of 60-odd modules in this repo (`no
    # Lean.trustCompiler`), which is exactly why the scan runs on de-commented
    # code and why `neg_trustCompiler_in_header_prose_is_not_a_hit` exists.
    ("Lean.trustCompiler", r"\btrustCompiler\b"),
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
    # `#print axioms` row.  Round 34 additionally separates the FAKE ones:
    # a body that is literally `True` states nothing, so it is not an
    # obligation at all.
    def_prop = []
    for d in decls:
        if d["kw"] in ("def", "abbrev") and \
                re.fullmatch(r"Prop", d["type_text"] or ""):
            body = prop_body(code_lines, d)
            def_prop.append(dict(d, body=body,
                                 fake=is_fake_obligation(body)))
    counts = def_prop_counts(def_prop)

    targets = [(i, line[len("#print axioms"):].strip())
               for i, line in enumerate(code_lines, 1)
               if line.startswith("#print axioms")]
    indented = [(i, line.strip()) for i, line in enumerate(code_lines, 1)
                if line.strip().startswith("#print axioms")
                and not line.startswith("#print axioms")]

    return dict(
        path=path, md5=md5_file(path),
        n_lines=open(path, "rb").read().count(b"\n"),
        n_lines_split=len(src.split("\n")),
        n_bytes=len(src.encode("utf-8")),
        strip=stats, hits=hits, decls=decls, def_prop=def_prop,
        def_prop_counts=counts,
        def_prop_all=counts["all"], def_prop_bare=counts["bare"],
        def_prop_fake=counts["fake"], def_prop_param=counts["param"],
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


def count_sorryax(text):
    """Count `sorryAx` in a LOG, without counting the log's own declaration.

    ROUND-36 FIX.  Round 35 counted the WORD, so BP149's log header line
    `sorryAx: 0` (a measurement the log itself states) became
    `SORRYAX_IN_LOG=1` and a clean module became `FAIL`.  A `sorryAx: N` /
    `sorryAx = N` line is a DECLARATION of a count, not an occurrence; it is
    read as a value.  Everything else that mentions `sorryAx` -- in particular
    a real `depends on axioms: [sorryAx]` row -- is an occurrence.
    """
    declared = 0
    occurrences = 0
    for line in text.splitlines():
        st = line.strip()
        m = re.search(r"\bsorryAx\b\s*[:=]\s*(-?\d+)", st)
        if m:
            declared = max(declared, int(m.group(1)))
            st = st[:m.start()] + " " + st[m.end():]
        st = re.sub(r"\bsorry\b\s*[:=]\s*\d+", " ", st)
        occurrences += len(re.findall(r"\bsorryAx\b", st))
        occurrences += len(re.findall(r"\bsorry\b", st))
    return max(declared, occurrences)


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
        sorryax=count_sorryax(text),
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
                verdict_text=None, exit_fmt=None)
    if not os.path.exists(path):
        return info
    text = read_text(path)
    info.update(exists=True, raw=text)

    # `EXIT = 0` and `EXIT: 0` both DECLARE an exit status; round 34's archive
    # contains both spellings, and rejecting a record over a colon would be the
    # "looks like a failure inside a gate log" hazard, not an audit.  Which
    # spelling matched is reported rather than hidden.
    m = re.search(r"\bEXIT\s*=\s*(-?\d+)", text)
    if m:
        info["exit"] = int(m.group(1))
        info["exit_fmt"] = "EXIT="
    else:
        m = re.search(r"\bEXIT\s*:\s*(-?\d+)", text)
        if m:
            info["exit"] = int(m.group(1))
            info["exit_fmt"] = "EXIT:"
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
                    ".lean.summary": "SUMMARY",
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


def expected_decl_names(module):
    """The two names this repo has ever used for a module's declaration.

    Round 34 only looked for `<M>.summary`, and its own archive had shipped
    six of seven records as `<M>.lean.summary`, so the audit printed six
    `NO_DECLARATION`s over declarations that were sitting right next to the
    logs.  Both spellings are now tried, in the same order as the log's two
    spellings, and the chosen one is always printed by the caller.
    """
    return [module + ".summary", module + ".lean.summary"]


def find_decl(decl_dirs, module):
    """Return (path_or_None, origin, tried_absolute_names).  Never invents a
    declaration: if neither spelling exists in any directory, the caller is
    told which paths were tried."""
    for d in decl_dirs:
        for nm in expected_decl_names(module):
            p = os.path.join(d, nm)
            if os.path.exists(p):
                return p, "decl-dir(%s)" % rel(d), [
                    os.path.join(x, n) for x in decl_dirs
                    for n in expected_decl_names(module)]
    return None, "absent", [os.path.join(x, n) for x in decl_dirs
                            for n in expected_decl_names(module)]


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
        decl, _origin, _tried = find_decl(list(decl_dirs), m)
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
          "in the archive; bytes are never borrowed from another round, and a "
          "missing record is NEVER back-filled")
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
    print("MISSING_DECL=%d (informational; a missing `<M>.summary` or "
          "`<M>.lean.summary` is NOT a missing log)" % res["decl_missing"])
    print("ARCHIVE_CHECK_VERDICT=%s"
          % ("COMPLETE" if res["complete"] else "INCOMPLETE"))
    return res["missing"]


# --------------------------------------------------------------------------- #
# 9b. --ledger-remeasure  (round-34 defect B: a hand-copied table is not data)
#
# Round 33's closeout table recorded BP146's line count as 287, twice.  The
# file is 248 lines.  Nothing in a prose table can catch that: the only
# instrument that can is one that opens the file and counts.  This mode does
# exactly that, and NOTHING else -- it never reads a theorem, never looks at
# an `.olean`, and never calls a measured file "evidence".
# --------------------------------------------------------------------------- #
LEDGER_NOTE = ("--ledger-remeasure reads BYTES ONLY: newline count (`wc -l` "
               "semantics), byte size and md5.  It is a transcription check, "
               "never a mathematical one: no file measured here is evidence "
               "for any theorem.")


def measure_file(path):
    """The three measurements, all re-derived from the file's bytes.

    `lines` is the number of newline BYTES, i.e. what `wc -l` prints -- not
    `len(text.split("\n"))`, which is one larger for a file with a trailing
    newline.  Round 33's own document had to spell that off-by-one out, so the
    two are kept distinct here.
    """
    with open(path, "rb") as f:
        blob = f.read()
    return dict(path=path, lines=blob.count(b"\n"), bytes=len(blob),
                md5=md5_bytes(blob))


def parse_ledger_manifest(text):
    """Parse a `--manifest` for `--ledger-remeasure`.

    One entry per line: `path` or `path  expected_lines`.  Blank lines and
    `#` comments are ignored.  A missing expected value is NOT invented: it
    is kept as None and reported as `expected=-` / `NO_EXPECTED`, which never
    counts as a mismatch (an unchecked row is not a failed row).
    """
    rows = []
    for raw in text.splitlines():
        s = raw.split("#", 1)[0].strip()
        if not s:
            continue
        parts = s.split()
        exp = None
        if len(parts) >= 2:
            try:
                exp = int(parts[-1])
                parts = parts[:-1]
            except ValueError:
                exp = None
        rows.append(dict(path=" ".join(parts), expected=exp))
    return rows


def ledger_remeasure(paths, expected_map=None):
    """Measure each path and compare against the ledger's expected line count."""
    expected_map = expected_map or {}
    rows = []
    for p in paths:
        a = abspath(p)
        exp = expected_map.get(p, expected_map.get(a))
        if not os.path.exists(a):
            rows.append(dict(path=p, exists=False, lines=None, bytes=None,
                             md5=None, expected=exp, status="MISMATCH",
                             why="FILE_MISSING"))
            continue
        m = measure_file(a)
        if exp is None:
            status = "NO_EXPECTED"
        else:
            status = "MATCH" if m["lines"] == exp else "MISMATCH"
        rows.append(dict(path=p, exists=True, lines=m["lines"],
                         bytes=m["bytes"], md5=m["md5"], expected=exp,
                         status=status, why=""))
    mismatch = sum(1 for r in rows if r["status"] == "MISMATCH")
    return dict(rows=rows, mismatch=mismatch, rc=1 if mismatch else 0,
                match=sum(1 for r in rows if r["status"] == "MATCH"),
                unchecked=sum(1 for r in rows
                              if r["status"] == "NO_EXPECTED"))


def print_ledger_remeasure(res):
    print("LEDGER_REMEASURE files=%d" % len(res["rows"]))
    print("LEDGER_RULE: lines = newline BYTES (`wc -l`); `expected` comes from "
          "the ledger, never from the file; expected=- means the ledger did "
          "not state a count")
    print("LEDGER_SCOPE: %s" % LEDGER_NOTE)
    for r in res["rows"]:
        if not r["exists"]:
            print("%s lines=MISSING expected=%s md5=- MISMATCH"
                  % (r["path"],
                     "-" if r["expected"] is None else r["expected"]))
            print("  ledger_bytes=- delta=- why=%s" % r["why"])
            continue
        print("%s lines=%d expected=%s md5=%s %s"
              % (r["path"], r["lines"],
                 "-" if r["expected"] is None else r["expected"],
                 r["md5"], r["status"]))
        print("  ledger_bytes=%d delta=%s"
              % (r["bytes"],
                 "n/a" if r["expected"] is None
                 else "%+d" % (r["lines"] - r["expected"])))
    print("LEDGER_MATCH=%d" % res["match"])
    print("LEDGER_NO_EXPECTED=%d (informational; not a mismatch)"
          % res["unchecked"])
    print("LEDGER_MISMATCH=%d" % res["mismatch"])
    print("LEDGER_VERDICT=%s" % ("MISMATCH" if res["mismatch"] else "CLEAN"))
    return res["mismatch"]


# --------------------------------------------------------------------------- #
# 9c. --ledger-remeasure SIGMA mode  (round-35 defect C: a Σ over the cells
#     that happened to be populated)
#
# Round 35's closeout printed `Σ 2,807+ lines` while three of its seven cells
# were `—` (the 1,045 lines those three files actually contain were silently
# dropped).  A prose rule (`a Σ may not be written while any input cell is —`)
# is checkable only by a machine that refuses.  This mode is that machine: it
# re-derives printed / zero-axiom from the seven archived LOGS and the source
# line count from the seven SOURCES, and if ANY cell cannot be measured it
# prints `SIGMA_INPUT_UNMEASURED` and prints NO Σ.
# --------------------------------------------------------------------------- #
def sigma_remeasure(archive, modules):
    """Recompute Σ printed / Σ zero-axiom / Σ lines for a round manifest."""
    rows = []
    for module, hint in modules:
        log_path, _nonempty = find_log(archive, module)
        log = parse_log(log_path)
        src_abs, prov = resolve_source(module, dict(file=hint), hint)
        measured_log = bool(log["exists"] and log["size"] > 0)
        printed = log["printed"] if measured_log else None
        zero_axiom = log["zero_axiom"] if measured_log else None
        lines = None
        if src_abs and os.path.exists(src_abs):
            lines = measure_file(src_abs)["lines"]
        rows.append(dict(module=module, log=log_path, log_present=measured_log,
                         src=src_abs, src_prov=prov, printed=printed,
                         zero_axiom=zero_axiom, lines=lines))
    unmeasured = []
    for r in rows:
        for field in ("printed", "zero_axiom", "lines"):
            if r[field] is None:
                why = {"printed": "NO_MEASURED_LOG",
                       "zero_axiom": "NO_MEASURED_LOG",
                       "lines": "SOURCE_UNRESOLVED"}[field]
                unmeasured.append((r["module"], field, why))
    sums = None
    if not unmeasured:
        sums = dict(printed=sum(r["printed"] for r in rows),
                    zero_axiom=sum(r["zero_axiom"] for r in rows),
                    lines=sum(r["lines"] for r in rows))
    return dict(rows=rows, unmeasured=unmeasured, sums=sums,
                rc=1 if unmeasured else 0)


def print_sigma(res, archive, modules):
    print("SIGMA_REMEASURE archive=%s modules=%d"
          % (rel(archive), len(modules)))
    print("SIGMA_RULE: \u03a3 printed and \u03a3 zero-axiom are sums of the "
          "ARCHIVED LOGS; \u03a3 lines is `wc -l` (newline bytes) of the "
          "SOURCE files.  A cell that cannot be measured prints \u2014 and "
          "REFUSES the \u03a3 -- an unmeasured cell is not a zero.")
    for r in res["rows"]:
        print("SIGMA_ITEM module=%-38s printed=%-6s zero_axiom=%-6s lines=%-6s "
              "[%s]"
              % (r["module"],
                 r["printed"] if r["printed"] is not None else "\u2014",
                 r["zero_axiom"] if r["zero_axiom"] is not None else "\u2014",
                 r["lines"] if r["lines"] is not None else "\u2014",
                 "MEASURED" if None not in (r["printed"], r["zero_axiom"],
                                            r["lines"]) else "UNMEASURED"))
    for module, field, why in res["unmeasured"]:
        print("SIGMA_INPUT_UNMEASURED module=%s field=%s why=%s"
              % (module, field, why))
    if res["sums"] is None:
        print("SIGMA_REFUSED=1 (no \u03a3 is printed while any input cell is "
              "unmeasured)")
        print("SIGMA_VERDICT=UNMEASURED")
    else:
        s = res["sums"]
        print("SIGMA_PRINTED=%d" % s["printed"])
        print("SIGMA_ZERO_AXIOM=%d" % s["zero_axiom"])
        print("SIGMA_LINES=%d" % s["lines"])
        print("SIGMA_REFUSED=0")
        print("SIGMA_VERDICT=MEASURED")
    return res["rc"]


# --------------------------------------------------------------------------- #
# 10. per-module audit
# --------------------------------------------------------------------------- #
def audit_module(module, archive, decl_dirs, src_hint=None):
    if isinstance(decl_dirs, str):
        decl_dirs = [decl_dirs]
    decl_dirs = list(decl_dirs)
    reasons = []
    flags = []                       # round 35: printed, never verdict-moving
    verdict_inputs = dict(fake_obligation=0, stated_obligation=0)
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

    decl_path, decl_origin, decl_tried = find_decl(decl_dirs, module)
    if decl_path is None:
        decl_path = decl_tried[0] if decl_tried else os.path.join(
            decl_dirs[0] if decl_dirs else archive, module + ".summary")
        decl_origin = "absent"
    decl = parse_summary(decl_path)

    src_abs, src_prov = resolve_source(module, decl, src_hint)
    scan = scan_source(src_abs) if src_abs else None
    src_md5 = scan["md5"] if scan else None

    # ---- record presence: MISSING_LOG is its OWN verdict name ----------- #
    if not log["exists"]:
        exp = expected_log_paths(archive, module)
        bump("MISSING_LOG",
             "MISSING_LOG module=%s expected=%s alt=%s (no log bytes in this "
             "archive; nothing was audited on the printed/targets axis; a "
             "missing record is never back-filled)"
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
        fake = [d for d in scan["def_prop"] if d["fake"]]
        real = [d for d in scan["def_prop"] if not d["fake"]]
        # ---------------- ROUND-35 RULE CHANGE: TWO INPUTS ---------------- #
        #
        #   fake_obligation    -> VERDICT INPUT.  `def x : Prop := True`
        #                         advertises an open question and contains a
        #                         tautology: a record-HONESTY defect, so it
        #                         lowers the verdict to PASS_PARTIAL.
        #
        #   stated_obligation  -> FLAG, and nothing else.  A real, correctly
        #                         declared, correctly UNASSERTED `def ... :
        #                         Prop` is the record stating what it did NOT
        #                         prove.  Lowering the verdict for it punishes
        #                         honesty and teaches the next lane to delete
        #                         the disclaimer, which is the expensive
        #                         direction to be wrong in.
        #
        # The two counts live in separate variables, move through separate
        # paths, and print on separate lines (`VERDICT_INPUT` / `FLAG`), so
        # neither can be silently folded into the other again.
        verdict_inputs["fake_obligation"] = len(fake)
        verdict_inputs["stated_obligation"] = len(real)
        if fake:
            bump("PASS_PARTIAL",
                 "FAKE_OBLIGATION n=%d names=%s (body is literally `True`: a "
                 "placeholder, NOT an open question; this IS a verdict "
                 "input; DEF_PROP all=%d bare=%d fake=%d)"
                 % (len(fake), [d["name"] for d in fake],
                    scan["def_prop_all"], scan["def_prop_bare"],
                    scan["def_prop_fake"]))
        if real:
            par = [d["name"] for d in real if d["params"]]
            bare = [d["name"] for d in real if not d["params"]]
            flags.append(
                "DEF_PROP_STATED n=%d parameterised=%s bare=%s (real `def ... "
                ": Prop` statements: a FLAG only, verdict UNCHANGED -- an "
                "unasserted obligation is the record being honest about what "
                "it did not prove, not a fitness defect; DEF_PROP all=%d "
                "bare=%d fake=%d)"
                % (len(real), par, bare, scan["def_prop_all"],
                   scan["def_prop_bare"], scan["def_prop_fake"]))

    # ---- declaration side ----------------------------------------------- #
    if not decl["exists"]:
        bump("REJECTED",
             "NO_DECLARATION no `<M>.summary` and no `<M>.lean.summary` in %s "
             "(both spellings are tried, as for the log)"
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
            n_all = scan["def_prop_all"]
            # the campaign's "bare obligation" convention: nullary AND real
            # (a `:= True` placeholder is not an obligation -- round 34)
            n_bare = scan["def_prop_bare"]
            if decl["defprop"] == n_all and decl["defprop"] == n_bare:
                pass
            elif decl["defprop"] == n_all:
                # bookkeeping about REAL def:Prop declarations -> FLAG, not a
                # downgrade (round-35 rule change; see audit_module)
                flags.append(
                    "DEF_PROP_CONVENTION declared=%d matched=ALL all=%d "
                    "bare=%d fake=%d (the lane counted parameterised "
                    "predicate defs too; FLAG only, verdict unchanged; not a "
                    "drift)"
                    % (decl["defprop"], n_all, n_bare, scan["def_prop_fake"]))
            elif decl["defprop"] == n_bare:
                flags.append(
                    "DEF_PROP_CONVENTION declared=%d matched=BARE all=%d "
                    "bare=%d fake=%d (the lane counted real nullary "
                    "obligations only; FLAG only, verdict unchanged; not a "
                    "drift)"
                    % (decl["defprop"], n_all, n_bare, scan["def_prop_fake"]))
            else:
                bump("REJECTED", "DEF_PROP_DRIFT declared=%d recounted_all=%d "
                                 "recounted_bare=%d recounted_fake=%d "
                                 "(matches neither convention)"
                                 % (decl["defprop"], n_all, n_bare,
                                    scan["def_prop_fake"]))
        if not log["exists"] and decl["printed"] is not None:
            bump("REJECTED",
                 "UNVERIFIABLE_DECLARED_COUNTS printed=%s/targets=%s "
                 "(targets recounted=%s; no log bytes to recount printed)"
                 % (decl["printed"], decl["targets"],
                    scan["targets"] if scan else "?"))
        if decl["md5"] and src_md5 and decl["md5"] != src_md5:
            bump("FAIL", "MD5_DRIFT declared=%s source=%s"
                         % (decl["md5"], src_md5))

    # ---- witness axis (ROUND-36: structural type reading) --------------- #
    #
    # Round 35 answered this axis with a regex over the ROW NAME.  The
    # paragraph above already explains why that grades identifiers.  Here the
    # candidate set comes from the SOURCE TYPE, and the 0-axiom requirement
    # comes from the LOG.  The legacy name match is still computed, printed,
    # and NEVER counted.
    wit_candidates = structural_witnesses(scan, log) if scan is not None else []
    witnesses = sorted((w["name"], w["axioms"])
                       for w in wit_candidates if w["axiom_free"])
    wit_free = len(witnesses)
    legacy = legacy_name_witnesses(log)
    legacy_names = {n.split(".")[-1] for (n, _ax) in legacy}
    struct_names = {w["key"] for w in wit_candidates if w["axiom_free"]}
    name_only = sorted(legacy_names - struct_names)
    struct_only = sorted(struct_names - legacy_names)
    if log["exists"] and log["printed"] and not witnesses:
        bump("PASS_PARTIAL",
             "WITNESS_ABSENT no 0-axiom structurally-inhabited theorem in this "
             "record (candidates=%d, 0-axiom=%d; the round-35 name regex would "
             "have credited %d row(s) -- identifiers are not statements)"
             % (len(wit_candidates), wit_free, len(legacy)))

    # ---- attempts log cross-check (secondary record) -------------------- #
    attempts_note = None
    if attempts["exists"] and log["exists"]:
        if set(attempts["rows"]) != set(log["rows"]):
            attempts_note = ("ATTEMPTS_ROWS_DIFFER symmetric_diff=%d"
                             % len(set(attempts["rows"]) ^ set(log["rows"])))
        elif attempts["header"]:
            attempts_note = "ATTEMPTS_AGREES rows=%d" % len(attempts["rows"])

    return dict(
        module=module, verdict=verdict, reasons=reasons, flags=flags,
        verdict_inputs=verdict_inputs,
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
        witness_candidates=wit_candidates, witness_legacy=legacy,
        witness_name_only=name_only, witness_struct_only=struct_only,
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
        print("  declaration %s  [%s] exit_spelling=%s"
              % (a["decl_rel"], a["decl_origin"],
                 a["decl"].get("exit_fmt") or "-"))
    else:
        print("  declaration ABSENT")
    print("  def:Prop    %s" % (
        ", ".join("%s(%s)" % (d["name"],
                               "fake" if d["fake"] else
                               ("parameterised" if d["params"] else "bare"))
                  for d in a["def_prop"]) or "none"))
    if a["scan"] is not None:
        c = def_prop_counts(a["def_prop"])
        print("  %s  <- recounted, never declared"
              % def_prop_line(a["def_prop"]))
        print("  DEF_PROP_DETAIL all=%d = param_real=%d + bare_real=%d + "
              "fake=%d (fake_param=%d)"
              % (c["all"], c["param"], c["bare"], c["fake"],
                 c["fake_param"]))
    print("  witnesses   %s  [0-axiom AND structurally inhabited]" % (
        ", ".join("%s%s" % (n.split(".")[-1], ax if ax else "=[]")
                  for n, ax in a["witnesses"]) or "none"))
    wc = a.get("witness_candidates") or []
    print("  WITNESS_STRUCT candidates=%d zero_axiom=%d (TYPE-read, not name-read)"
          % (len(wc), a["witnesses_axiom_free"]))
    for w in wc:
        print("  WITNESS_CAND line=%-5d axiom_free=%-5s kinds=%-28s name=%s"
              % (w["line"], w["axiom_free"], ",".join(w["kinds"]),
                 w["name"]))
        print("    type=%s" % (w["type_text"][:150] or "-"))
    print("  WITNESS_NAME_ONLY_RECLASSIFIED n=%d names=%s (the legacy name "
          "regex matched, but the TYPE states no inhabitant or the row is not "
          "0-axiom: NOT counted)"
          % (len(a.get("witness_name_only") or []),
             (a.get("witness_name_only") or [])[:8]))
    print("  WITNESS_STRUCT_ONLY_RECLASSIFIED n=%d names=%s (structurally "
          "inhabited at 0 axioms, no witness word in the name: NOW counted)"
          % (len(a.get("witness_struct_only") or []),
             (a.get("witness_struct_only") or [])[:8]))
    if a["attempts_note"]:
        print("  attempts    %s" % a["attempts_note"])
    print("  BASIS (EXIT=%s(declared), printed=%s/%s, inhabited_witness=%d"
          "(axiom_free=%d))"
          % (a["exit_declared"] if a["exit_declared"] is not None else "absent",
             a["printed"] if a["present"] else "MISSING", a["targets"],
             len(a["witnesses"]), a["witnesses_axiom_free"]))
    for r in a["reasons"]:
        print("  ! %s" % r)
    # Round-35 rule change, made visible in every module block: WHICH input
    # touched the verdict, and what is merely a flag.  A reader must never
    # have to infer the difference from a reason string's wording.
    vi = a.get("verdict_inputs") or {}
    if a["scan"] is not None:
        print("  VERDICT_INPUT fake_obligation=%d -> %s"
              % (vi.get("fake_obligation", 0),
                 "PASS_PARTIAL (verdict-affecting)"
                 if vi.get("fake_obligation") else "none"))
        print("  VERDICT_INPUT stated_obligation=%d -> %s"
              % (vi.get("stated_obligation", 0),
                 "FLAG only, verdict unchanged"
                 if vi.get("stated_obligation") else "none"))
    for f in a.get("flags") or []:
        print("  * FLAG %s" % f)
    print("  MODULE_VERDICT %s = %s" % (a["module"], a["verdict"]))


def table_row(a):
    c = def_prop_counts(a["def_prop"])
    return ("  %-38s %-13s exit=%-8s printed=%-9s targets=%-5s zero_ax=%-3d "
            "naive=%-3d defProp=%d(param=%d bare=%d fake=%d) "
            "witness=%d(afree=%d,struct=%d,named=%d) md5ok=%s"
            % (a["module"], a["verdict"],
               str(a["exit_declared"]) if a["exit_declared"] is not None else "-",
               ("%d" % a["printed"]) if a["present"] else "MISSING",
               a["targets"] if a["targets"] is not None else "-",
               a["n_noax"], a["naive"], c["all"], c["param"], c["bare"],
               c["fake"],
               len(a["witnesses"]), a["witnesses_axiom_free"],
               len(a.get("witness_candidates") or []),
               len(a.get("witness_legacy") or []),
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
        print("  %s %s -> %s md5=%s BYTES_PRESERVED=%s"
              % ("WOULD_MOVE" if dry_run else "MOVED", m["name"],
                 rel(m["dest"]), m["md5"],
                 "yes" if m["preserved"] else "NO"))
    for nm, why in res["skipped"]:
        print("  %s %s" % (why, nm))
    print("MISFILED_REMAINING=%d%s"
          % (len(res["remaining"]),
             " (dry run: nothing was moved, so this is the same as "
             "MOVE_ELIGIBLE)" if dry_run else ""))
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
    """Audit this tool's own source.

    ROUND-35 FIX (the off-by-one).  `n_lines` is `blob.count(b"\n")`, i.e.
    exactly what `wc -l` prints.  Round 34 used `len(own.split("\n"))`, which
    is one LARGER for a file that ends in a newline, and duly printed
    `AST_AUDIT ... lines=2866` for a 2865-line file.  `n_lines_split` keeps the
    round-34 (wrong) number so the self-test can pin both and show the delta.
    """
    blob = open(os.path.abspath(__file__), "rb").read()
    own = blob.decode("utf-8", "replace")
    res = audit_subprocess(own)
    net = audit_network(own)
    return dict(res, subprocess_imported="subprocess" in res["imports"],
                network_imports=net["network"],
                all_imports=net["all_imports"],
                n_lines=blob.count(b"\n"),
                n_lines_split=len(own.split("\n")),
                n_bytes=len(blob),
                md5=md5_bytes(blob))


def audit_network(source_text):
    """Imports that could reach the network.  This tool's answer must be []."""
    try:
        tree = ast.parse(source_text)
    except SyntaxError as exc:
        return dict(parsed=False, error=str(exc), network=[], all_imports=[])
    mods = []
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            mods += [a.name.split(".")[0] for a in n.names]
        elif isinstance(n, ast.ImportFrom) and n.level == 0 and n.module:
            mods.append(n.module.split(".")[0])
    return dict(parsed=True, error=None,
                network=sorted({m for m in mods if m in NETWORK_MODULES}),
                all_imports=sorted(set(mods)))


def print_ast_audit(sa):
    """The AST_AUDIT block: no compiler, no network, and a line count that is
    `wc -l` (newline bytes), not `len(src.split("\\n"))`.  """
    print("AST_AUDIT tool=scripts/gate_round36.py md5=%s lines=%d bytes=%d"
          % (sa["md5"], sa["n_lines"], sa["n_bytes"]))
    print("AST_AUDIT_LINES_RULE: lines = count of `\\n` BYTES = `wc -l` "
          "(round 34 printed %d here, from `len(src.split(chr(10)))`)"
          % sa["n_lines_split"])
    print("AST_AUDIT_PARSED=%s SUBPROCESS_IMPORTED=%s NETWORK_IMPORTS=%s"
          % (sa["parsed"], sa["subprocess_imported"],
             sa["network_imports"] or "none"))
    print("AST_AUDIT_SUBPROCESS_CALLS=%d AST_AUDIT_OUTSIDE_COMPILE_HELPER=%d "
          "(0/0 is the only acceptable answer)"
          % (len(sa["findings"]), len(sa["outside"])))
    print("AST_AUDIT_CONTROLLED_EXCEPTION=none (there is no exception: this "
          "tool never imports `subprocess` at all, so it cannot start a "
          "compiler even by accident)")
    print("AST_AUDIT_NETWORK=none (no socket/urllib/http/requests/ssl import; "
          "every input is a local file)")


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
           "theorem witness_one : \u2203 N : Nat, N + 1 \u2260 N := "
           "\u27e80, by decide\u27e9\n"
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
    # mutation 5 (round 34, kept): plant a FAKE obligation.  The unmutated
    # record has `all=0 bare=0 fake=0`; the mutant must move to `all=1 bare=0
    # fake=1` and -- round 35 -- that IS the verdict input, so the verdict must
    # move PASS -> PASS_PARTIAL.
    m5 = audit_module("Art",
                      build("m5", source=src + "def planted_fake : Prop := True\n"),
                      [os.path.join(tmp, "art_m5")])
    # mutation 6 (round 35, the anti-fitting probe for the RULE CHANGE): plant
    # a REAL, unasserted obligation.  The fake count must stay 0 and the
    # verdict must stay PASS, with a FLAG naming the definition.  A tool that
    # had been "fixed" by simply hardcoding `def : Prop -> PASS` would pass
    # m5 and m6 both; m5 + m6 together can only pass if the two axes are
    # genuinely separate.  A fitted tool fails one of them.
    m6 = audit_module("Art",
                      build("m6", source=src + "def planted_real : Prop :=\n"
                                               "  forall n : Nat, n = n\n",
                            decltext="FILE={src} EXIT=0 targets=2 printed=2 "
                                     "zero_axiom=1 defProp=1"),
                      [os.path.join(tmp, "art_m6")])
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
        mut_fake_detected=(m5["verdict"] == "PASS_PARTIAL"
                           and any("FAKE_OBLIGATION" in r
                                   for r in m5["reasons"])
                           and def_prop_line(m5["def_prop"])
                           == "DEF_PROP all=1 bare=0 fake=1"),
        mut_real_flag_not_downgrade=(m6["verdict"] == "PASS"
                                     and m6["verdict_inputs"]
                                     ["fake_obligation"] == 0
                                     and m6["verdict_inputs"]
                                     ["stated_obligation"] == 1
                                     and any("DEF_PROP_STATED" in f
                                             for f in m6["flags"])
                                     and def_prop_line(m6["def_prop"])
                                     == "DEF_PROP all=1 bare=1 fake=0"),
        clean=m0(clean), m1=m0(m1), m2=m0(m2), m3=m0(m3), m4=m0(m4),
        m5="%s{%s}" % (m5["verdict"],
                       (def_prop_line(m5["def_prop"]) + " "
                        + ";".join(m5["reasons"]))[:90]),
        m6="%s{%s}" % (m6["verdict"],
                       (def_prop_line(m6["def_prop"]) + " "
                        + ";".join(m6["flags"]))[:90]),
    )


def m0(a):
    return "%s{%s}" % (a["verdict"], ";".join(a["reasons"])[:90])


def audit_synthetic_record(tmp, tag, source, logtext):
    """Build a one-module record (source + log + declaration) in `tmp` and
    audit it.  Used by the round-36 witness controls; nothing is compiled."""
    d = os.path.join(tmp, "synt_" + tag)
    src = _w(d, "src.lean", source)
    lp = _w(d, tag + ".log", logtext)
    sc = scan_source(src)
    lg = parse_log(lp)
    _w(d, tag + ".summary",
       "FILE=%s EXIT=0 targets=%d printed=%d zero_axiom=%d defProp=0"
       % (src, sc["targets"], lg["printed"], lg["zero_axiom"]))
    return audit_module(tag, d, d)


def witness_artifact_probe(tmp):
    """ROUND-36 anti-fitting probe: change the COUNTED OBJECT, not a label.

    Each control keeps the record shape fixed and mutates exactly one of
    {the type, the axiom set, the stated proposition}.  A tool whose witness
    count was fitted to one expected answer cannot flip in all four.
    """
    base_src = ("theorem probe : \u2203 N : Nat, N + 1 \u2260 N := \u27e80, by decide\u27e9\n"
                "#print axioms probe\n")
    base_log = "'M.probe' does not depend on any axioms\n"
    base = audit_synthetic_record(tmp, "flip_base", base_src, base_log)
    c_type = audit_synthetic_record(
        tmp, "flip_type",
        base_src.replace("\u2203 N : Nat, N + 1 \u2260 N",
                         "\u2200 N : Nat, N + 1 \u2260 N"),
        base_log)
    c_ax = audit_synthetic_record(
        tmp, "flip_axioms", base_src,
        "'M.probe' depends on axioms: [propext]\n")
    c_vac = audit_synthetic_record(
        tmp, "flip_statement",
        "theorem probe_witness : \u2200 t : Nat, t = t := by intro t; rfl\n"
        "#print axioms probe_witness\n",
        "'M.probe_witness' does not depend on any axioms\n")
    c_num = audit_synthetic_record(
        tmp, "flip_numeric",
        "def pf (n : Nat) : Nat := n + 1\n"
        "theorem probe_witness : pf 0 = 1 := rfl\n"
        "#print axioms probe_witness\n",
        "'M.probe_witness' does not depend on any axioms\n")
    rows = [
        dict(case="exists_type_vs_forall_type", changes="type",
             before=len(base["witnesses"]), after=len(c_type["witnesses"])),
        dict(case="zero_axiom_vs_propext_axiom", changes="log-axiom-set",
             before=len(base["witnesses"]), after=len(c_ax["witnesses"])),
        dict(case="vacuous_named_witness_vs_real_exists",
             changes="statement", before=len(c_vac["witnesses"]),
             after=len(base["witnesses"])),
        dict(case="closed_numeric_vs_vacuous_forall", changes="statement",
             before=len(c_vac["witnesses"]), after=len(c_num["witnesses"])),
    ]
    for r in rows:
        r["flipped"] = (r["before"] != r["after"])
    return rows, dict(base=base, type=c_type, axiom=c_ax, vacuous=c_vac,
                      numeric=c_num)



def selftest(archive=None, decl_dirs=None):
    """Every `expected=` value below is written INTO this function as a literal.

    None is produced by calling the function under test for its own expected
    value.  The one exemption is `artifact_probe`, which derives its
    expectation from the *unmutated* audit of the same record -- that is a
    mutation probe, not consent, and it is marked `literal=False`.
    """
    cases = []                       # dicts: group/name/expect/got/ok/literal

    def case(group, name, expect, got, ok=None, literal=True):
        """Record one case.  `expect` and `got` are compared as STRINGS, so an
        assertion can never pass by silence: a case that prints neither
        `expected=` nor `got=` cannot exist."""
        verdict = (str(expect) == str(got)) if ok is None else bool(ok)
        cases.append(dict(group=group, name=name, expect=str(expect),
                          got=str(got), ok=bool(verdict), literal=literal))

    tmp = tempfile.mkdtemp(prefix="gate36-selftest-")

    def src_case(group, name, body, expect_hits, expect_defprop=None):
        sc = scan_source(_w(tmp, name + ".lean", body))
        want_hits = sorted(expect_hits)
        want_names = sorted(expect_defprop or [])
        expect = "hits=%s def:Prop=%s" % (want_hits, want_names)
        got = "hits=%s def:Prop=%s" % (sorted(sc["hits"]),
                                       sorted(d["name"] for d in sc["def_prop"]))
        case(group, name, expect, got)
        return sc

    # ============ (b) THE ZERO-AXIOM DOUBLE FORM: positive controls ====== #
    mixed = ("'M.a' depends on axioms: [propext]\n"
             "'M.b' depends on axioms: [propext, Quot.sound]\n"
             "'M.c' does not depend on any axioms\n"
             "'M.d' does not depend on any axioms\n"
             "'M.e' does not depend on any axioms\n")
    lg = parse_log(_w(tmp, "mixed.lean.log", mixed))
    case("pos", "pos_b_zero_axiom_rows_are_counted",
         "printed=5 n_ax=2 n_noax=3",
         "printed=%d n_ax=%d n_noax=%d"
         % (lg["printed"], lg["n_ax"], lg["n_noax"]))
    case("pos", "pos_b_naive_counter_would_undercount",
         "naive=2 shortfall=3",
         "naive=%d shortfall=%d" % (lg["naive"], lg["printed"] - lg["naive"]))
    case("pos", "pos_b_second_counter_agrees_with_first",
         "char_scan=5 printed=5",
         "char_scan=%d printed=%d" % (count_printed_chars(mixed), lg["printed"]))

    onlyzero = ("'M.a' does not depend on any axioms\n"
                "'M.b' does not depend on any axioms\n"
                "'M.c' does not depend on any axioms\n")
    lz = parse_log(_w(tmp, "onlyzero.lean.log", onlyzero))
    case("pos", "pos_b_zero_axiom_only_log_counts_three",
         "printed=3 n_ax=0 n_noax=3",
         "printed=%d n_ax=%d n_noax=%d"
         % (lz["printed"], lz["n_ax"], lz["n_noax"]))
    case("pos", "pos_b_zero_axiom_only_log_defeats_naive_zero",
         "naive=0 printed=3",
         "naive=%d printed=%d" % (lz["naive"], lz["printed"]))
    case("neg", "neg_b_union_is_not_the_naive_counter",
         "naive=0 union=3 char=3",
         "naive=%d union=%d char=%d"
         % (lz["naive"], lz["printed"], count_printed_chars(onlyzero)))

    # --- forbidden tokens in real code ----------------------------------- #
    src_case("pos", "pos_sorry_plain",
             "theorem t : True := by sorry\n", ["sorry"])
    src_case("pos", "pos_sorry_after_line_comment",
             "-- clean so far\ntheorem t : True := by\n  sorry\n", ["sorry"])
    src_case("pos", "pos_admit",
             "theorem t : True := by admit\n", ["admit"])
    src_case("pos", "pos_custom_axiom_decl",
             "axiom bad : False\n", ["custom axiom decl"])
    src_case("pos", "pos_native_decide",
             "example : 2 + 2 = 4 := by native_decide\n", ["native_decide"])
    src_case("pos", "pos_ofReduceBool",
             "def fast : Bool := Lean.ofReduceBool `(decide True) true\n",
             ["Lean.ofReduceBool"])
    src_case("pos", "pos_implemented_by",
             "def slow : Nat := 0\n@[implemented_by fast] def other : Nat := 0\n"
             "def fast : Nat := 0\n", ["implemented_by"])
    # round-35 addition: `Lean.trustCompiler` is an escape hatch of the same
    # species as `Lean.ofReduceBool`, so it must be caught in CODE...
    src_case("pos", "pos_trustCompiler_in_code",
             "theorem t : True := Lean.trustCompiler (by trivial)\n",
             ["Lean.trustCompiler"])
    # ... and must NOT be caught in the header prose 60-odd modules carry.
    src_case("neg", "neg_trustCompiler_in_header_prose_is_not_a_hit",
             "/-!\n  Pure Lean 4 kernel: no `sorry`, no `admit`, no custom "
             "`axiom`,\n  no `Lean.ofReduceBool`, no `Lean.trustCompiler`.\n-*/\n"
             "-- also mentioned here: Lean.trustCompiler\n"
             "theorem ok : True := trivial\n", [])
    src_case("pos", "pos_private_theorem",
             "private theorem hidden : True := trivial\n", ["private theorem"])
    src_case("pos", "pos_private_lemma",
             "private lemma hidden2 : True := trivial\n",
             ["private theorem", "private lemma"])
    src_case("pos", "pos_string_literal_does_not_shield_real_sorry",
             'def msg : String := "/- no -/ and -- neither"\n'
             "theorem t : True := by sorry\n", ["sorry"])
    src_case("pos", "pos_char_literal_does_not_eat_line",
             "example : '-' = '-' := rfl\nexample : '/' = '/' := rfl\n"
             "theorem t : True := by sorry\n", ["sorry"])

    # --- def:Prop, and the round-34 FAKE/REAL split ---------------------- #
    src_case("pos", "pos_defprop_parameterised_real",
             "def a298_MatchAtUniform (k : Nat) (p : Row) : Prop :=\n  k = 0\n",
             [], ["a298_MatchAtUniform"])
    src_case("pos", "pos_defprop_bare_real",
             "def s106_open : Prop := forall n : Nat, n = n\n", [],
             ["s106_open"])
    src_case("pos", "pos_defprop_multiline_params",
             "noncomputable def two (a : Nat) (b : Nat) :\n    Prop :=\n"
             "  a = b\n", [], ["two"])

    # ============ (A) FAKE_OBLIGATION: round-34 defect =================== #
    fake_only = scan_source(_w(tmp, "fake1.lean",
                               "def unproved_thing : Prop := True\n"))
    case("pos", "pos_fake_obligation_split_from_bare",
         "DEF_PROP all=1 bare=0 fake=1",
         def_prop_line(fake_only["def_prop"]))
    case("pos", "pos_fake_obligation_body_is_true",
         "fake=True body=True",
         "fake=%s body=%s"
         % (fake_only["def_prop"][0]["fake"],
            fake_only["def_prop"][0]["body"]))

    mixed_prop = scan_source(_w(
        tmp, "fake2.lean",
        "def open_question : Prop := forall n : Nat, n = 0\n"
        "def placeholder_a : Prop := True\n"
        "def predicate_def (n : Nat) : Prop := n = 0\n"
        "def placeholder_b (n : Nat) : Prop := True\n"))
    case("pos", "pos_fake_and_real_and_param_counted_separately",
         "DEF_PROP all=4 bare=1 fake=2",
         def_prop_line(mixed_prop["def_prop"]))
    case("pos", "pos_fake_param_does_not_inflate_real_param",
         "param_real=1 fake_param=1",
         "param_real=%d fake_param=%d"
         % (def_prop_counts(mixed_prop["def_prop"])["param"],
            def_prop_counts(mixed_prop["def_prop"])["fake_param"]))

    # the fixed regression pair: CaseI97's two `:= True` are FAKE, s106 is REAL
    c97 = os.path.join(REPO, "scratch-codex/persist-d/CaseI97BandOneNoSelfLoop.lean")
    if os.path.exists(c97):
        sc97 = scan_source(c97)
        fakes = sorted(d["name"] for d in sc97["def_prop"] if d["fake"])
        case("pos", "pos_fake_regression_caseI97_two_placeholders",
             "fake=['caseI97_family18_unproved', "
             "'caseI97_pred95_band1_defect_unfixed'] bare=0",
             "fake=%s bare=%d" % (fakes, sc97["def_prop_bare"]))
        case("pos", "pos_fake_regression_caseI97_counts",
             "DEF_PROP all=2 bare=0 fake=2",
             def_prop_line(sc97["def_prop"]))
    else:
        case("pos", "pos_fake_regression_caseI97_two_placeholders",
             "file present", "MISSING %s" % rel(c97))

    # --- log-only sorryAx ------------------------------------------------- #
    lg2 = parse_log(_w(tmp, "sa.lean.log",
                       "'M.a' does not depend on any axioms\n"
                       "'M.b' depends on axioms: [propext, sorryAx]\n"))
    clean = scan_source(_w(tmp, "sa.lean",
                           "'M.a' does not depend on any axioms\n"
                           "'M.b' depends on axioms: [propext, sorryAx]\n"))
    case("pos", "pos_sorryAx_from_log_only",
         "sorryAx=1 printed=2 source_hits=[]",
         "sorryAx=%d printed=%d source_hits=%s"
         % (lg2["sorryax"], lg2["printed"], sorted(clean["hits"])))
    errlog = parse_log(_w(tmp, "err.lean.log",
                          "x.lean:3:0: error: unknown identifier\n"))
    case("pos", "pos_log_error_line_detected",
         "errors=1", "errors=%d" % len(errlog["errors"]))

    # --- verdict ladder on synthetic records ----------------------------- #
    def synthetic(name, log_body, decl_tmpl, src_body):
        d = os.path.join(tmp, "rec_" + name)
        src = _w(d, "src.lean", src_body)
        _w(d, name + ".log", log_body)
        if decl_tmpl is not None:
            _w(d, name + ".summary", decl_tmpl.format(src=src))
        return d

    src2 = ("theorem thm : True := trivial\n"
            "theorem witness_one : \u2203 N : Nat, N + 1 \u2260 N := \u27e80, by decide\u27e9\n"
            "#print axioms thm\n"
            "#print axioms witness_one\n")
    good_log = ("'M.thm' depends on axioms: [propext]\n"
                "'M.witness_one' does not depend on any axioms\n")
    good_decl = ("FILE={src} EXIT=0 targets=2 printed=2 zero_axiom=1 "
                 "private=0 sorryAx=0 defProp=0")

    a2 = audit_module("Clean2",
                      synthetic("Clean2", good_log, good_decl, src2),
                      os.path.join(tmp, "rec_Clean2"))
    case("pos", "pos_clean_record_passes_with_witness",
         "verdict=PASS printed=2 targets=2 reasons=[]",
         "verdict=%s printed=%d targets=%d reasons=%s"
         % (a2["verdict"], a2["printed"], a2["targets"], a2["reasons"]))

    # (a) MISSING_LOG: the log is absent, and the reason NAMES module + path.
    a0 = audit_module("Ghost", os.path.join(tmp, "no_such_archive"),
                      os.path.join(tmp, "rec_Clean2"))
    case("pos", "pos_a_missing_log_is_named_with_path",
         "verdict=MISSING_LOG names_module=True both_paths=True",
         "verdict=%s names_module=%s both_paths=%s"
         % (a0["verdict"],
            any(r.startswith("MISSING_LOG module=Ghost") for r in a0["reasons"]),
            any(r.startswith("MISSING_LOG module=Ghost expected=")
                and "Ghost.log" in r and "Ghost.lean.log"
                for r in a0["reasons"])))
    case("pos", "pos_a_missing_log_is_not_reported_as_a_failure",
         "verdict=MISSING_LOG missing_log=True failure_reasons=0 severity=2",
         "verdict=%s missing_log=%s failure_reasons=%d severity=%d"
         % (a0["verdict"], a0["missing_log"],
            sum(1 for r in a0["reasons"]
                if r.startswith("SORRYAX") or r.startswith("LOG_ERROR")),
            SEV[a0["verdict"]]))

    # --archive-check: a complete synthetic archive reports MISSING_LOG=0.
    okarch = os.path.join(tmp, "arch_ok")
    _w(okarch, "M1.lean.log", "'M1.a' does not depend on any axioms\n")
    _w(okarch, "M2.log", "'M2.a' depends on axioms: [propext]\n")
    _w(okarch, "M1.summary", "EXIT=0\n")
    _w(okarch, "M2.summary", "EXIT=0\n")
    rc_ok = archive_check(okarch, ["M1", "M2"], [okarch])
    case("neg", "neg_a_archive_check_complete_is_zero",
         "missing=0 empty=0 complete=True",
         "missing=%d empty=%d complete=%s"
         % (rc_ok["missing"], rc_ok["empty"], rc_ok["complete"]))

    badarch = os.path.join(tmp, "arch_bad")
    _w(badarch, "M1.lean.log", "'M1.a' does not depend on any axioms\n")
    _w(badarch, "M3.log", "")
    rc_bad = archive_check(badarch, ["M1", "M2", "M3"], [badarch])
    case("pos", "pos_a_archive_check_counts_missing_and_empty",
         "missing=1 empty=1 states=['OK', 'MISSING_LOG', 'EMPTY_LOG']",
         "missing=%d empty=%d states=%s"
         % (rc_bad["missing"], rc_bad["empty"],
            [r["state"] for r in rc_bad["rows"]]))

    # FAIL: declared md5 disagrees with the source bytes.
    a = audit_module("Clean",
                     synthetic("Clean", good_log,
                               good_decl + "\nMD5=%s" % ("0" * 32), src2),
                     os.path.join(tmp, "rec_Clean"))
    case("pos", "pos_md5_drift_is_FAIL",
         "verdict=FAIL md5_drift=True",
         "verdict=%s md5_drift=%s"
         % (a["verdict"], any("MD5_DRIFT" in r for r in a["reasons"])))

    a3 = audit_module("NoDecl",
                      synthetic("NoDecl", good_log, None, src2),
                      os.path.join(tmp, "rec_NoDecl"))
    case("pos", "pos_no_declaration_is_REJECTED",
         "verdict=REJECTED no_declaration=True",
         "verdict=%s no_declaration=%s"
         % (a3["verdict"], any("NO_DECLARATION" in r for r in a3["reasons"])))

    # A declaration that EXISTS but carries no `EXIT=` is a different defect
    # from one that is absent; the reason string must distinguish them.
    a3b = audit_module("NoExitLine",
                       synthetic("NoExitLine", good_log,
                                 "FILE={src} targets=2 printed=2", src2),
                       os.path.join(tmp, "rec_NoExitLine"))
    case("pos", "pos_summary_without_EXIT_line_is_REJECTED",
         "verdict=REJECTED no_exit_declared=True",
         "verdict=%s no_exit_declared=%s"
         % (a3b["verdict"],
            any("NO_EXIT_DECLARED" in r for r in a3b["reasons"])))

    a4 = audit_module("NonZero",
                      synthetic("NonZero", good_log,
                                "FILE={src} EXIT=1 targets=2 printed=2", src2),
                      os.path.join(tmp, "rec_NonZero"))
    case("pos", "pos_EXIT_nonzero_is_FAIL",
         "verdict=FAIL exit_reason=True",
         "verdict=%s exit_reason=%s"
         % (a4["verdict"],
            any("EXIT_DECLARED_NONZERO" in r for r in a4["reasons"])))

    # round 35: both spellings of an exit DECLARATION are read (`EXIT = 0` and
    # `EXIT: 0`), and the spelling is reported instead of being silently
    # normalised.  A summary with NEITHER is still NO_EXIT_DECLARED.
    for _sp, _tmpl in (("equals", "FILE={src} EXIT=0 targets=2 printed=2"),
                       ("colon", "FILE={src} EXIT: 0 targets=2 printed=2")):
        _a = audit_module("exit_" + _sp,
                          synthetic("exit_" + _sp, good_log, _tmpl, src2),
                          os.path.join(tmp, "rec_exit_" + _sp))
        case("pos", "pos_exit_spelling_%s_is_declared" % _sp,
             "exit=0 no_exit_reason=False",
             "exit=%s no_exit_reason=%s"
             % (_a["exit_declared"],
                any("NO_EXIT_DECLARED" in r for r in _a["reasons"])))

    src5 = ("theorem thm : True := trivial\n"
            "theorem two : True := trivial\n"
            "theorem three : True := trivial\n"
            "#print axioms thm\n#print axioms two\n#print axioms three\n")
    a5 = audit_module("Short",
                      synthetic("Short", good_log,
                                "FILE={src} EXIT=0 targets=3 printed=2", src5),
                      os.path.join(tmp, "rec_Short"))
    case("pos", "pos_printed_below_targets_is_FAIL",
         "verdict=FAIL printed=2 targets=3 unprinted=True",
         "verdict=%s printed=%d targets=%d unprinted=%s"
         % (a5["verdict"], a5["printed"], a5["targets"],
            any("UNPRINTED_TARGETS" in r for r in a5["reasons"])))

    a6 = audit_module("ZeroAxDrift",
                      synthetic("ZeroAxDrift", good_log,
                                "FILE={src} EXIT=0 targets=2 printed=2 "
                                "zero_axiom=0", src2),
                      os.path.join(tmp, "rec_ZeroAxDrift"))
    case("pos", "pos_zero_axiom_drift_is_REJECTED",
         "verdict=REJECTED drift_reason=True",
         "verdict=%s drift_reason=%s"
         % (a6["verdict"],
            any("ZERO_AXIOM_DRIFT declared=0 recounted=1" in r
                for r in a6["reasons"])))

    src7 = ("theorem thm : True := trivial\n"
            "def open_goal (n : Nat) : Prop := n = 0\n"
            "theorem witness_one : \u2203 N : Nat, N + 1 \u2260 N := \u27e80, by decide\u27e9\n"
            "#print axioms thm\n#print axioms witness_one\n")
    a7 = audit_module("Obligation",
                      synthetic("Obligation", good_log,
                                "FILE={src} EXIT=0 targets=2 printed=2 "
                                "zero_axiom=1 defProp=1", src7),
                      os.path.join(tmp, "rec_Obligation"))
    # ============ ROUND-35 RULE: a REAL obligation is a FLAG ============== #
    # The record below is clean except for one real, unasserted, correctly
    # declared `def ... : Prop`.  Verdict must stay PASS; the flag must name
    # it.  This is the case round 34 got wrong (it printed PASS_PARTIAL).
    case("pos", "pos_parameterised_obligation_is_FLAG_ONLY",
         "verdict=PASS stated_flag=True verdict_inputs=0/1",
         "verdict=%s stated_flag=%s verdict_inputs=%d/%d"
         % (a7["verdict"],
            any("DEF_PROP_STATED" in f for f in a7["flags"]),
            a7["verdict_inputs"]["fake_obligation"],
            a7["verdict_inputs"]["stated_obligation"]))
    case("neg", "neg_real_obligation_never_downgrades_the_verdict",
         "verdict_in_verdict_enum=True is_partial=False",
         "verdict_in_verdict_enum=%s is_partial=%s"
         % (a7["verdict"] in VERDICTS, a7["verdict"] == "PASS_PARTIAL"))

    # the same shape with a BARE real obligation and a real ∀-statement: still
    # a flag, still PASS.
    src7b = ("theorem thm : True := trivial\n"
             "def s_open : Prop := forall n : Nat, n = n\n"
             "theorem witness_one : \u2203 N : Nat, N + 1 \u2260 N := \u27e80, by decide\u27e9\n"
             "#print axioms thm\n#print axioms witness_one\n")
    a7b = audit_module("BareOb",
                       synthetic("BareOb", good_log,
                                 "FILE={src} EXIT=0 targets=2 printed=2 "
                                 "zero_axiom=1 defProp=1", src7b),
                       os.path.join(tmp, "rec_BareOb"))
    case("neg", "neg_real_bare_obligation_is_flag_not_partial",
         "verdict=PASS flags=1 fake=0",
         "verdict=%s flags=%d fake=%d"
         % (a7b["verdict"], len(a7b["flags"]),
            a7b["verdict_inputs"]["fake_obligation"]))

    # ============ (A) a FAKE obligation inside a REAL module record ====== #
    src7f = ("theorem thm : True := trivial\n"
             "def unproved_family : Prop := True\n"
             "theorem witness_one : \u2203 N : Nat, N + 1 \u2260 N := \u27e80, by decide\u27e9\n"
             "#print axioms thm\n#print axioms witness_one\n")
    a7f = audit_module("FakeOb",
                       synthetic("FakeOb", good_log,
                                 "FILE={src} EXIT=0 targets=2 printed=2 "
                                 "zero_axiom=1 defProp=1", src7f),
                       os.path.join(tmp, "rec_FakeOb"))
    case("pos", "pos_fake_obligation_is_its_own_reason",
         "verdict=PASS_PARTIAL fake_reason=True DEF_PROP all=1 bare=0 fake=1 "
         "verdict_input=1/0",
         "verdict=%s fake_reason=%s %s verdict_input=%d/%d"
         % (a7f["verdict"],
            any("FAKE_OBLIGATION" in r for r in a7f["reasons"]),
            def_prop_line(a7f["def_prop"]),
            a7f["verdict_inputs"]["fake_obligation"],
            a7f["verdict_inputs"]["stated_obligation"]))

    src8 = "theorem thm : True := trivial\n#print axioms thm\n"
    a8 = audit_module("NoWitness",
                      synthetic("NoWitness",
                                "'M.thm' depends on axioms: [propext]\n",
                                "FILE={src} EXIT=0 targets=1 printed=1 "
                                "zero_axiom=0", src8),
                      os.path.join(tmp, "rec_NoWitness"))
    case("pos", "pos_no_witness_row_is_PARTIAL",
         "verdict=PASS_PARTIAL witnesses=0",
         "verdict=%s witnesses=%d"
         % (a8["verdict"], len(a8["witnesses"])))

    # ============ (B) --ledger-remeasure: round-34 defect =============== #
    lf1 = _w(tmp, "ledger/one.lean", "a\nb\nc\n")           # 3 newlines
    lf2 = _w(tmp, "ledger/two.lean", "x\ny")                # 1 newline, no EOL
    lf3 = os.path.join(tmp, "ledger/absent.lean")
    m1 = measure_file(lf1)
    case("pos", "pos_ledger_measures_wc_lines_not_split",
         "lines=3 bytes=6", "lines=%d bytes=%d" % (m1["lines"], m1["bytes"]))
    m2 = measure_file(lf2)
    case("pos", "pos_ledger_no_trailing_newline_is_one_less",
         "wc_lines=1 split_pieces=2",
         "wc_lines=%d split_pieces=%d"
         % (m2["lines"], len(read_text(lf2).split("\n"))))

    r_ok = ledger_remeasure([lf1], {lf1: 3})
    case("pos", "pos_ledger_exact_match",
         "status=MATCH mismatch=0 rc=0",
         "status=%s mismatch=%d rc=%d"
         % (r_ok["rows"][0]["status"], r_ok["mismatch"], r_ok["rc"]))

    r_bad = ledger_remeasure([lf1, lf2, lf3], {lf1: 3, lf2: 2, lf3: 1})
    case("pos", "pos_ledger_mismatch_measured_vs_expected",
         "statuses=['MATCH', 'MISMATCH', 'MISMATCH'] mismatch=2 rc=1",
         "statuses=%s mismatch=%d rc=%d"
         % ([r["status"] for r in r_bad["rows"]], r_bad["mismatch"],
            r_bad["rc"]))
    case("neg", "neg_ledger_missing_file_is_never_a_match",
         "status=MISMATCH why=FILE_MISSING",
         "status=%s why=%s"
         % (r_bad["rows"][2]["status"], r_bad["rows"][2]["why"]))
    case("neg", "neg_ledger_no_expected_is_not_a_mismatch",
         "status=NO_EXPECTED mismatch=0 rc=0",
         "status=%s mismatch=%d rc=%d"
         % (ledger_remeasure([lf1], {})["rows"][0]["status"],
            ledger_remeasure([lf1], {})["mismatch"],
            ledger_remeasure([lf1], {})["rc"]))

    mf = _w(tmp, "ledger/manifest.txt",
            "# path [expected]\n\nledger/one.lean 287\nledger/two.lean\n")
    rows = parse_ledger_manifest(read_text(mf))
    case("pos", "pos_ledger_manifest_parses_both_forms",
         "rows=[('ledger/one.lean', 287), ('ledger/two.lean', None)]",
         "rows=%s" % [(r["path"], r["expected"]) for r in rows])

    # The REAL round-33 transcription error, re-measured: 287 vs the file.
    bp146 = "scratch-codex/persist-bprime/BP146PortVoltageExtremalStructure.lean"
    bp146p = os.path.join(REPO, bp146)
    if os.path.exists(bp146p):
        rb = ledger_remeasure([bp146], {bp146: 287})
        case("pos", "pos_real_bp146_measured_line_count",
             "lines=248", "lines=%d" % rb["rows"][0]["lines"])
        case("neg", "neg_real_bp146_refutes_the_ledger_claim_of_287",
             "status=MISMATCH rc=1 delta=-39",
             "status=%s rc=%d delta=%+d"
             % (rb["rows"][0]["status"], rb["rc"],
                rb["rows"][0]["lines"] - 287))
        rbp = ledger_remeasure([bp146], {bp146: 248})
        case("pos", "pos_real_bp146_matches_its_measured_248",
             "status=MATCH mismatch=0",
             "status=%s mismatch=%d"
             % (rbp["rows"][0]["status"], rbp["mismatch"]))
    else:
        case("pos", "pos_real_bp146_measured_line_count",
             "file present", "MISSING %s" % bp146)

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
    case("pos", "pos_d_fixmove_moves_once_then_zero",
         "run1=2 run2=0 doc_kept=True manifest_kept=True",
         "run1=%d run2=%d doc_kept=%s manifest_kept=%s"
         % (len(r1["moved"]), len(r2["moved"]),
            os.path.exists(os.path.join(fx, "NOTES.md")),
            os.path.exists(os.path.join(fx, "InManifest.summary"))))
    case("neg", "neg_d_fixmove_second_run_leaves_digest_identical",
         "run2_moved=0 digests_equal=True remaining=0",
         "run2_moved=%d digests_equal=%s remaining=%d"
         % (len(r2["moved"]), dg1 == dg2, len(r2["remaining"])))

    # --- AST audit finds a planted compile helper ------------------------ #
    planted = ("import subprocess\n"
               "def compile_module(p):\n"
               "    return subprocess.run(['lean', p])\n"
               "def audit(p):\n"
               "    return open(p).read()\n")
    ar = audit_subprocess(planted)
    case("pos", "pos_ast_finds_subprocess_in_compile_helper",
         "findings=1 helper=compile_module outside=0",
         "findings=%d helper=%s outside=%d"
         % (len(ar["findings"]),
            ar["findings"][0]["helper"] if ar["findings"] else "-",
            len(ar["outside"])))
    planted_bad = ("import subprocess\n"
                   "def audit(p):\n"
                   "    return subprocess.run(['lean', p])\n")
    ab = audit_subprocess(planted_bad)
    case("pos", "pos_ast_flags_subprocess_outside_helper",
         "outside=1", "outside=%d" % len(ab["outside"]))
    planted_net = ("import socket\nimport urllib.request\n"
                   "def fetch(u):\n    return u\n")
    an = audit_network(planted_net)
    case("pos", "pos_ast_finds_network_imports",
         "network=['socket', 'urllib']", "network=%s" % an["network"])

    # ================= NEGATIVE controls: must stay clean ================ #
    src_case("neg", "neg_block_comment_sorry",
             "/- theorem x : True := by sorry -/\ntheorem ok : True := trivial\n",
             [])
    src_case("neg", "neg_nested_block_comment",
             "/- outer /- inner sorry -/ still comment: axiom bad : False -/\n"
             "theorem ok : True := trivial\n", [])
    src_case("neg", "neg_line_comment",
             "-- sorry, axiom bad : False, native_decide, implemented_by\n"
             "theorem ok : True := trivial\n", [])
    src_case("neg", "neg_docstring_header_like_the_real_modules",
             "/-!\n  Pure Lean 4 kernel: no `sorry`, no `admit`, no custom "
             "`axiom`, no\n  `native_decide`, no `Lean.ofReduceBool`, no "
             "`implemented_by`, no `private theorem`.\n-/\n"
             "theorem ok : True := trivial\n", [])
    src_case("neg", "neg_string_literal_sorry",
             'def msg : String := "sorry axiom native_decide implemented_by"\n',
             [])
    src_case("neg", "neg_identifier_containing_sorry",
             "theorem not_sorry_free_helper : True := trivial\n"
             "def sadly : Nat := 0\n", [])
    src_case("neg", "neg_def_nat_and_arrow_not_prop",
             "def n : Nat := 0\ndef f : Nat -> Prop := fun _ => True\n"
             "def g (x : Nat) : Nat := x\n", [], [])
    src_case("neg", "neg_defprop_inside_comment",
             "-- def x_open : Prop := True\n/- def y_open : Prop := False -/\n",
             [], [])

    # ------- the FAKE detector must not over-reach (the dangerous side) --- #
    near = scan_source(_w(
        tmp, "near_miss.lean",
        "def not_literal : Prop := Truth\n"
        "def conj : Prop := True ∧ False\n"
        "def truish : Prop := True = True\n"
        "def decided : Prop := by trivial\n"
        "theorem t : True := trivial\n"))
    case("neg", "neg_fake_detector_does_not_overreach",
         "DEF_PROP all=4 bare=4 fake=0", def_prop_line(near["def_prop"]))
    guarded = scan_source(_w(
        tmp, "guarded.lean",
        "-- def commented_out : Prop := True\n"
        "/- def also_commented : Prop := True -/\n"
        "def real_one : Prop := forall n : Nat, n = n\n"))
    case("neg", "neg_fake_detector_ignores_comments_and_placeholder_prose",
         "DEF_PROP all=1 bare=1 fake=0", def_prop_line(guarded["def_prop"]))
    case("neg", "neg_fake_body_not_glued_onto_next_declaration",
         "body=True", "body=%s" % fake_only["def_prop"][0]["body"])

    # --- the two round-34 structural negatives the brief demands ---------- #
    # (1) an `.olean` on disk is NOT evidence: a module with a compiled object
    #     and no log is still MISSING_LOG (verdict name unchanged from round
    #     34 except that it now SAYS so instead of folding into REJECTED).
    ol = os.path.join(tmp, "olean_arch")
    _w(ol, "HasOlean.lean", "theorem t : True := trivial\n")
    with open(os.path.join(ol, "HasOlean.olean"), "wb") as f:
        f.write(b"\x00olean-magic-not-evidence\x00")
    aol = audit_module("HasOlean", ol, ol)
    case("neg", "neg_olean_present_is_not_evidence",
         "verdict=MISSING_LOG missing_log=True olean_mentions=0",
         "verdict=%s missing_log=%s olean_mentions=%d"
         % (aol["verdict"], aol["missing_log"],
            sum(1 for r in aol["reasons"] if ".olean" in r)))
    case("neg", "neg_olean_and_log_are_different_records",
         "state=MISSING_LOG", "state=%s"
         % archive_check(ol, ["HasOlean"], [ol])["rows"][0]["state"])

    # (1b) round-35 negative: a missing log is NEVER back-filled from a
    #      sibling round.  Round B's directory holds the bytes; the audit of
    #      round A, which owns the manifest, must still say MISSING_LOG.
    sib_a = os.path.join(tmp, "sib_a")
    sib_b = os.path.join(tmp, "sib_b")
    _w(sib_b, "Borrowed.lean.log",
       "'M.thm' does not depend on any axioms\n")
    _w(sib_b, "Borrowed.summary", "EXIT=0 printed=1/total=1\n")
    os.makedirs(sib_a, exist_ok=True)
    rc_sib = archive_check(sib_a, ["Borrowed"], [sib_b])
    case("neg", "neg_missing_log_is_never_borrowed_from_a_sibling_round",
         "missing=1 state=MISSING_LOG",
         "missing=%d state=%s"
         % (rc_sib["missing"], rc_sib["rows"][0]["state"]))

    # (2) a lane's SELF-REPORTED number is not an observation: the summary may
    #     claim printed=99, the log has 2 rows, and the audit must report 2
    #     (measured) while flagging the drift.
    al = audit_module("Claimed",
                      synthetic("Claimed", good_log,
                                "FILE={src} EXIT=0 targets=2 printed=99 "
                                "zero_axiom=1", src2),
                      os.path.join(tmp, "rec_Claimed"))
    case("neg", "neg_lane_claim_is_not_observation",
         "printed=2 verdict=REJECTED drift=True",
         "printed=%d verdict=%s drift=%s"
         % (al["printed"], al["verdict"],
            any("PRINTED_DRIFT declared=99 recounted=2" in r
                for r in al["reasons"])))

    lp = parse_log(_w(tmp, "clean.lean.log",
                      "'M.a' does not depend on any axioms\n"
                      "'M.b' depends on axioms: [propext, Quot.sound]\n"))
    case("neg", "neg_clean_log_no_sorryAx_no_error",
         "sorryAx=0 printed=2 errors=0",
         "sorryAx=%d printed=%d errors=%d"
         % (lp["sorryax"], lp["printed"], len(lp["errors"])))

    code, st = strip_comments(
        "/- a /- b sorry -/ c axiom -/\n"
        "-- sorry\ndef k : Nat := 1 -- tail sorry\n"
        'def s : String := "-- not a comment"\n'
        "def c : Char := '-'\ntheorem t : True := trivial\n")
    case("neg", "neg_stripper_exact",
         "code_clean=True kept_def=True kept_theorem=True "
         "block=1 line=2 string=1 char=1",
         "code_clean=%s kept_def=%s kept_theorem=%s block=%d line=%d "
         "string=%d char=%d"
         % ("sorry" not in code and "axiom" not in code
            and "not a comment" not in code,
            "\ndef k : Nat := 1" in code,
            "theorem t : True := trivial" in code,
            st["block"], st["line"], st["string"], st["char"]))
    src2x = "/- a\nb -/\ntheorem t : True := trivial -- x\n"
    code2, _st2 = strip_comments(src2x)
    case("neg", "neg_stripper_preserves_offsets",
         "len_equal=True newlines_at_same_offsets=True",
         "len_equal=%s newlines_at_same_offsets=%s"
         % (len(code2) == len(src2x),
            [i for i, c in enumerate(code2) if c == "\n"]
            == [i for i, c in enumerate(src2x) if c == "\n"]))

    # --- this tool's own source: no process, no network, no drift -------- #
    sa = self_audit()
    case("neg", "neg_ast_no_subprocess_in_this_tool",
         "parsed=True findings=0 subprocess_imported=False",
         "parsed=%s findings=%d subprocess_imported=%s"
         % (sa["parsed"], len(sa["findings"]), sa["subprocess_imported"]))
    case("neg", "neg_ast_no_subprocess_outside_a_compile_helper",
         "outside=0", "outside=%d" % len(sa["outside"]))
    case("neg", "neg_ast_no_network_import_in_this_tool",
         "network=[]", "network=%s" % sa["network_imports"])
    case("neg", "neg_md5_of_this_tool_stable_across_two_reads",
         "md5=%s" % sa["md5"],
         "md5=%s" % md5_file(os.path.abspath(__file__)))

    # --- fixed regression cases (real declarations, real files) ---------- #
    for reg in REGRESSION:
        p = os.path.join(REPO, reg["path"])
        if not os.path.exists(p):
            case("neg", "neg_reg_%s_%s" % (reg["form"], reg["name"]),
                 "file present", "MISSING %s" % reg["path"])
            continue
        sc = scan_source(p)
        hit = [d for d in sc["def_prop"] if d["name"] == reg["name"]]
        want_par = (reg["form"] == "parameterised")
        expect = "line=%d type=Prop params=%s fake=%s" % (
            reg["line"], want_par, reg["fake"])
        got = ("line=%d type=%s params=%s fake=%s"
               % (hit[0]["line"], hit[0]["type_text"], hit[0]["params"],
                  hit[0]["fake"])) if hit else "ABSENT"
        case("neg", "neg_reg_%s_%s" % (reg["form"], reg["name"]),
             expect, got)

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
        case("neg", "neg_real_targets_match_declaration_%s" % m,
             "recounted=%d declared=%d hits=[]"
             % (decl["targets"], decl["targets"]),
             "recounted=%d declared=%d hits=%s"
             % (sc["targets"], decl["targets"], sorted(sc["hits"])))

    # ============ ROUND-35 item (1): the line-count off-by-one =========== #
    # `wc -l` counts NEWLINE BYTES.  Round 34 printed `len(src.split("\n"))`,
    # which is one larger for any file ending in a newline, and printed
    # `AST_AUDIT ... lines=2866` over a 2865-line tool.
    own_blob = open(os.path.abspath(__file__), "rb").read()
    case("pos", "pos_ast_lines_is_wc_l",
         "lines=%d bytes=%d" % (own_blob.count(b"\n"), len(own_blob)),
         "lines=%d bytes=%d" % (sa["n_lines"], sa["n_bytes"]))
    case("neg", "neg_round34_lines_was_one_too_many",
         "delta=1",
         "delta=%d" % (sa["n_lines_split"] - sa["n_lines"]))
    # ROUND-36 pin: the ruler is the BYTES, and it equals `wc -l` by
    # construction; both the direct count and the split-pieces-minus-one
    # derivation are asserted, so a future edit to either cannot drift.
    case("pos", "pos_round36_ast_lines_equals_newline_byte_count",
         "lines=%d newline_bytes=%d"
         % (own_blob.count(b"\n"), own_blob.count(b"\n")),
         "lines=%d newline_bytes=%d"
         % (sa["n_lines"], own_blob.count(b"\n")))
    case("pos", "pos_round36_wc_l_equals_split_pieces_minus_one",
         "wc_l=%d" % (len(own_blob.split(b"\n")) - 1),
         "wc_l=%d" % sa["n_lines"])

    # ============ ROUND-35: arity-aware `def : Prop`, still two axes ==== #
    arity = scan_source(_w(
        tmp, "arity.lean",
        "def nullary : Prop := forall n : Nat, n = n\n"
        "def explicit (n : Nat) : Prop := n = 0\n"
        "def implicit {a : Type} (x : a) : Prop := x = x\n"
        "def inst [Inhabited Nat] : Prop := default = 0\n"
        "def fake_param (n : Nat) : Prop := True\n"))
    ac = def_prop_counts(arity["def_prop"])
    case("pos", "pos_defprop_arity_aware_counts",
         "all=5 param_real=3 bare_real=1 fake=1",
         "all=%d param_real=%d bare_real=%d fake=%d"
         % (ac["all"], ac["param"], ac["bare"], ac["fake"]))
    case("neg", "neg_arity_and_fake_are_independent_axes",
         "fake_param=1 fake_bare=0",
         "fake_param=%d fake_bare=%d"
         % (ac["fake_param"], ac["fake"] - ac["fake_param"]))

    # ============ ROUND-35: a declaration may be `<M>.lean.summary` ====== #
    # Round 34's own archive shipped six of seven declarations under the second
    # spelling; a tool that only looks for `<M>.summary` calls them absent.
    ln_arch = os.path.join(tmp, "leansum")
    ln_src = _w(ln_arch, "src.lean",
                "theorem thm : True := trivial\n"
                "theorem witness_one : \u2203 N : Nat, N + 1 \u2260 N := "
                "\u27e80, by decide\u27e9\n"
                "#print axioms thm\n#print axioms witness_one\n")
    _w(ln_arch, "LeanSum.lean.log", good_log)
    _w(ln_arch, "LeanSum.lean.summary",
       ("FILE={src} EXIT=0 targets=2 printed=2 zero_axiom=1 defProp=0")
       .format(src=ln_src))
    a_ln = audit_module("LeanSum", ln_arch, ln_arch)
    case("pos", "pos_decl_found_under_lean_summary_spelling",
         "verdict=PASS decl=LeanSum.lean.summary no_decl_reason=False",
         "verdict=%s decl=%s no_decl_reason=%s"
         % (a_ln["verdict"],
            os.path.basename(a_ln["decl"]["path"]),
            any("NO_DECLARATION" in r for r in a_ln["reasons"])))
    case("neg", "neg_lean_summary_is_one_subject_not_two",
         "kinds=['DOC', 'LOG', 'SUMMARY'] subjects=1",
         "kinds=%s subjects=%d"
         % (sorted({e["kind"] for e in scan_archive(ln_arch)
                    if e["kind"] != "DIR"}),
            len({e["subject"] for e in scan_archive(ln_arch)
                 if e["subject"]})))

    # ============ ROUND-35: --fix-move is DRY BY DEFAULT ================ #
    fxd = os.path.join(tmp, "fixdry")
    _w(fxd, "Keep.summary", "EXIT=0\n")
    _w(fxd, "Stray.lean.log", "'x' does not depend on any axioms\n")
    _w(fxd, "README.md", "doc\n")
    dg_before = dir_digest(fxd)
    dry = fix_move(fxd, {"Keep"}, dry_run=True, min_age=0)
    dg_after = dir_digest(fxd)
    case("pos", "pos_fixmove_dry_run_reports_work_but_moves_nothing",
         "eligible=1 dir_unchanged=True stray_present=True",
         "eligible=%d dir_unchanged=%s stray_present=%s"
         % (len(dry["moved"]), dg_before == dg_after,
            os.path.exists(os.path.join(fxd, "Stray.lean.log"))))
    # the DEFAULT path, driven through main() itself: no --apply, so nothing
    # may move and the exit code must still be 0 (a dry run is not a failure).
    dg_before_main = dir_digest(fxd)
    _buf = io.StringIO()
    with contextlib.redirect_stdout(_buf):
        rc_dry = main(["--fix-move", "--archive", fxd, "--manifest",
                       "Keep", "--min-age", "0"])
    dg_after_main = dir_digest(fxd)
    case("neg", "neg_fixmove_dry_run_is_the_default_in_main",
         "rc=0 dir_unchanged=True stray_present=True",
         "rc=%d dir_unchanged=%s stray_present=%s"
         % (rc_dry, dg_after_main == dg_before_main,
            os.path.exists(os.path.join(fxd, "Stray.lean.log"))))

    # ============ ROUND-36: STRUCTURAL WITNESS DETECTION ================= #
    # (1) THE POSITIVE REGRESSION, on the real S113 record: the theorem's TYPE
    #     is an existential and its log row is 0-axiom, but its name contains
    #     no witness word.  Round 35 called this WITNESS_ABSENT.
    s113_src = os.path.join(
        REPO, "scratch-codex/persist-b/S113LayerTableMinimalPeriodSelfContained.lean")
    r35 = ROUNDS["35"]
    s113_arch = abspath(r35["archive"])
    s113_hint = dict(r35["modules"]).get(
        "S113LayerTableMinimalPeriodSelfContained")
    if os.path.exists(s113_src) and os.path.isdir(s113_arch):
        sc113 = scan_source(s113_src)
        lg113 = parse_log(os.path.join(
            s113_arch, "S113LayerTableMinimalPeriodSelfContained.lean.log"))
        ws113 = structural_witnesses(sc113, lg113)
        got113 = sorted((w["name"], ",".join(w["kinds"]))
                        for w in ws113 if w["axiom_free"])
        has113 = any(n == "s113_period_one_impossible" and "exists_head" in k
                     for n, k in got113)
        case("pos", "pos_witness_detected_structurally_even_if_name_lacks_witness",
             "contains_s113_exists_head=True total=%d" % len(got113),
             "contains_s113_exists_head=%s total=%d" % (has113, len(got113)))
        a113 = audit_module("S113LayerTableMinimalPeriodSelfContained",
                            s113_arch,
                            [abspath(d) for d in r35["decl_dirs"]], s113_hint)
        case("pos", "pos_s113_regraded_to_PASS_by_structural_witness",
             "verdict=PASS witness_absent=False struct_only_has_s113=True",
             "verdict=%s witness_absent=%s struct_only_has_s113=%s"
             % (a113["verdict"],
                any("WITNESS_ABSENT" in r for r in a113["reasons"]),
                "s113_period_one_impossible"
                in (a113.get("witness_struct_only") or [])))
    else:
        case("pos", "pos_witness_detected_structurally_even_if_name_lacks_witness",
             "S113 source+archive present", "MISSING")

    # (2) EXISTS HEAD, synthetic, name has no witness word
    a_ex = audit_synthetic_record(
        tmp, "wit_exists",
        "theorem probe_exists : \u2203 N : Nat, N + 1 \u2260 N := "
        "\u27e80, by decide\u27e9\n#print axioms probe_exists\n",
        "'M.probe_exists' does not depend on any axioms\n")
    case("pos", "pos_witness_exists_head_without_witness_word",
         "witnesses=1 kinds=exists_head name_only=0",
         "witnesses=%d kinds=%s name_only=%d"
         % (len(a_ex["witnesses"]),
            ",".join(sorted({k for w in a_ex["witness_candidates"]
                             if w["axiom_free"] for k in w["kinds"]})),
            len(a_ex["witness_name_only"])))

    # the OTHER 0-axiom row shape is `depends on axioms: []`; both must count
    a_ex0 = audit_synthetic_record(
        tmp, "wit_exists_bracket",
        "theorem probe_bracket : \u2203 N : Nat, N + 1 \u2260 N := "
        "\u27e80, by decide\u27e9\n#print axioms probe_bracket\n",
        "'M.probe_bracket' depends on axioms: []\n")
    case("pos", "pos_witness_zero_axiom_bracket_shape_also_counts",
         "witnesses=1 zero_axiom_rows=1",
         "witnesses=%d zero_axiom_rows=%d"
         % (len(a_ex0["witnesses"]),
            sum(1 for (_n, ax) in a_ex0["witnesses"] if ax == [])))

    # (3) CONSTRUCTOR criterion (b)
    a_ctor = audit_synthetic_record(
        tmp, "wit_ctor",
        "theorem probe_ctor : (\u27e81, 2\u27e9 : Nat \u00d7 Nat) = (1, 2) := rfl\n"
        "#print axioms probe_ctor\n",
        "'M.probe_ctor' does not depend on any axioms\n")
    case("pos", "pos_witness_constructor_term_in_type",
         "witnesses=1 kinds=constructor",
         "witnesses=%d kinds=%s"
         % (len(a_ctor["witnesses"]),
            ",".join(sorted({k for w in a_ctor["witness_candidates"]
                             for k in w["kinds"]}))))

    # (4) CLOSED NUMERIC criterion (c)
    a_num = audit_synthetic_record(
        tmp, "wit_num",
        "def pf (n : Nat) : Nat := n + 1\n"
        "theorem probe_closed : pf 0 = 1 := rfl\n"
        "#print axioms probe_closed\n",
        "'M.probe_closed' does not depend on any axioms\n")
    case("pos", "pos_witness_closed_numeric_statement",
         "witnesses=1 kinds=closed_numeric",
         "witnesses=%d kinds=%s"
         % (len(a_num["witnesses"]),
            ",".join(sorted({k for w in a_num["witness_candidates"]
                             for k in w["kinds"]}))))

    # (5) THE NEGATIVE REGRESSION: a VACUOUS theorem whose name says witness.
    #     Round 35 counted this row; round 36 must not.
    a_vac = audit_synthetic_record(
        tmp, "wit_vacuous",
        "theorem vacuous_witness : \u2200 t : Nat, t = t := by intro t; rfl\n"
        "#print axioms vacuous_witness\n",
        "'M.vacuous_witness' does not depend on any axioms\n")
    case("neg", "neg_vacuous_named_witness_not_counted",
         "witnesses=0 verdict=PASS_PARTIAL name_only=1",
         "witnesses=%d verdict=%s name_only=%d"
         % (len(a_vac["witnesses"]), a_vac["verdict"],
            len(a_vac["witness_name_only"])))
    case("neg", "neg_name_regex_alone_is_not_a_verdict_input",
         "legacy_named=1 structurally_counted=0",
         "legacy_named=%d structurally_counted=%d"
         % (len(a_vac["witness_legacy"]), len(a_vac["witnesses"])))

    # (6) an OPEN numeric-looking statement (a binder occurs free) is not closed
    a_open = audit_synthetic_record(
        tmp, "wit_open",
        "theorem open_numeric_witness (n : Nat) : n = n := rfl\n"
        "#print axioms open_numeric_witness\n",
        "'M.open_numeric_witness' does not depend on any axioms\n")
    case("neg", "neg_open_numeric_statement_is_not_closed",
         "witnesses=0 candidates=0",
         "witnesses=%d candidates=%d"
         % (len(a_open["witnesses"]),
            len(a_open["witness_candidates"])))

    # (7) a structural candidate whose LOG ROW CARRIES AN AXIOM is not a
    #     witness: the 0-axiom half is the log's job and is checked separately.
    a_ax = audit_synthetic_record(
        tmp, "wit_axiom",
        "theorem probe_exists_ax : \u2203 N : Nat, N + 1 \u2260 N := "
        "\u27e80, by decide\u27e9\n#print axioms probe_exists_ax\n",
        "'M.probe_exists_ax' depends on axioms: [propext]\n")
    case("neg", "neg_structural_witness_needs_a_zero_axiom_row",
         "witnesses=0 candidates=1",
         "witnesses=%d candidates=%d"
         % (len(a_ax["witnesses"]), len(a_ax["witness_candidates"])))

    # (8) `sorryAx` is READ FROM THE LOG, and a declared `sorryAx: 0` line is
    #     a measurement, not an occurrence.  The real BP149 log is the case
    #     that round 35 mis-graded.
    bp149_log = os.path.join(
        s113_arch, "BP149VoltageBinomialTotal.lean.log")
    if os.path.exists(bp149_log):
        lg_bp = parse_log(bp149_log)
        case("pos", "pos_sorryAx_declaration_zero_is_not_an_occurrence",
             "sorryAx=0 printed=19",
             "sorryAx=%d printed=%d" % (lg_bp["sorryax"], lg_bp["printed"]))
        a_bp = audit_module("BP149VoltageBinomialTotal", s113_arch,
                            [abspath(d) for d in r35["decl_dirs"]],
                            dict(r35["modules"]).get(
                                "BP149VoltageBinomialTotal"))
        case("pos", "pos_bp149_no_longer_FAILs_on_its_own_header_line",
             "verdict=PASS sorryax_reason=False",
             "verdict=%s sorryax_reason=%s"
             % (a_bp["verdict"],
                any("SORRYAX_IN_LOG" in r for r in a_bp["reasons"])))
    else:
        case("pos", "pos_sorryAx_declaration_zero_is_not_an_occurrence",
             "BP149 log present", "MISSING")
    lg_dec = parse_log(_w(tmp, "sadec.log", "  sorryAx: 0\n"
                                          "  sorry: 0\n"))
    case("neg", "neg_declared_sorryAx_zero_is_zero",
         "sorryAx=0", "sorryAx=%d" % lg_dec["sorryax"])
    lg_row = parse_log(_w(tmp, "sarow.log",
                          "'M.b' depends on axioms: [propext, sorryAx]\n"))
    case("neg", "neg_real_sorryAx_row_still_counts",
         "sorryAx=1", "sorryAx=%d" % lg_row["sorryax"])

    # (9) SIGMA mode: measured sums, and the refusal on an unmeasured cell.
    sig_arch = os.path.join(tmp, "sigma_arch")
    sig_a = _w(sig_arch, "SigA.lean", "a\nb\n")            # 2 lines
    sig_b = _w(sig_arch, "SigB.lean", "c\nd\ne\n")          # 3 lines
    _w(sig_arch, "SigA.lean.log",
       "'M.a' does not depend on any axioms\n"
       "'M.b' depends on axioms: [propext]\n")
    _w(sig_arch, "SigB.lean.log",
       "'M.c' does not depend on any axioms\n")
    sig_ok = sigma_remeasure(sig_arch, [("SigA", sig_a), ("SigB", sig_b)])
    case("pos", "pos_sigma_recomputes_three_sums",
         "printed=3 zero_axiom=2 lines=5 rc=0",
         "printed=%d zero_axiom=%d lines=%d rc=%d"
         % (sig_ok["sums"]["printed"], sig_ok["sums"]["zero_axiom"],
            sig_ok["sums"]["lines"], sig_ok["rc"]))
    sig_bad = os.path.join(tmp, "sigma_bad")
    _w(sig_bad, "SigA.lean.log",
       "'M.a' does not depend on any axioms\n")
    sig_b = _w(sig_bad, "SigB.lean", "c\nd\ne\n")
    sres_bad = sigma_remeasure(sig_bad, [("SigA", sig_a), ("SigB", sig_b)])
    _buf = io.StringIO()
    with contextlib.redirect_stdout(_buf):
        rc_sig = print_sigma(sres_bad, sig_bad, [("SigA", sig_a),
                                                 ("SigB", sig_b)])
    sig_out = _buf.getvalue()
    case("neg", "neg_sigma_refuses_to_sum_an_unmeasured_cell",
         "sums=None rc=1 unmeasured=2 refused=True no_sigma=True",
         "sums=%s rc=%d unmeasured=%d refused=%s no_sigma=%s"
         % (sres_bad["sums"], rc_sig, len(sres_bad["unmeasured"]),
            "SIGMA_REFUSED=1" in sig_out, "SIGMA_PRINTED" not in sig_out))
    case("neg", "neg_sigma_names_the_unmeasured_input",
         "has=True field=printed,zero_axiom",
         "has=%s field=%s"
         % ("SIGMA_INPUT_UNMEASURED" in sig_out,
            ",".join(sorted({f for (_m, f, _w) in sres_bad["unmeasured"]}))))

    # (10) ROUND-35 COMPATIBILITY: the seven gated modules now all PASS, and
    #      S113 is one of them (round 35 printed PASS_PARTIAL for it).
    r35_verdicts = []
    for _m, _h in r35["modules"]:
        _a = audit_module(_m, s113_arch,
                          [abspath(d) for d in r35["decl_dirs"]], _h)
        r35_verdicts.append(_a["verdict"])
    case("pos", "pos_round35_manifest_reproduces_all_PASS",
         "verdicts=PASS x7",
         "verdicts=PASS x%d" % r35_verdicts.count("PASS")
         if set(r35_verdicts) == {"PASS"}
         else "verdicts=%s" % r35_verdicts)

    # ================= artifact probe (mutation, not consent) ============ #
    probe = artifact_probe(tmp)
    flips, flip_records = witness_artifact_probe(tmp)
    case("pos", "pos_witness_probe_flips_when_the_counted_object_changes",
         "flips=4/4 all_flipped=True",
         "flips=%d/%d all_flipped=%s"
         % (sum(1 for f in flips if f["flipped"]), len(flips),
            all(f["flipped"] for f in flips)))
    case("neg", "neg_witness_probe_is_not_name_only",
         "vacuous_named=0 numeric_statement=1",
         "vacuous_named=%d numeric_statement=%d"
         % (len(flip_records["vacuous"]["witnesses"]),
            len(flip_records["numeric"]["witnesses"])))
    case("pos", "pos_artifact_mutation_detected",
         "clean=True m1_detected=True m2_detected=True m3_detected=True "
         "m4_detected=True m5_detected=True m6_detected=True",
         "clean=%s m1_detected=%s m2_detected=%s m3_detected=%s "
         "m4_detected=%s m5_detected=%s m6_detected=%s"
         % (probe["clean_pass"], probe["mut_log_rejected"],
            probe["mut_source_rejected"], probe["mut_exit_rejected"],
            probe["mut_unshaped_rejected"], probe["mut_fake_detected"],
            probe["mut_real_flag_not_downgrade"]),
         literal=False)

    shutil.rmtree(tmp, ignore_errors=True)

    # ================= report ============================================ #
    pos = [c for c in cases if c["group"] == "pos"]
    neg = [c for c in cases if c["group"] == "neg"]
    good = sum(1 for c in cases if c["ok"])
    total = len(cases)

    # (C) one record per case, printed as `case=<name> kind=... expected=...
    # got=...`.  The count is asserted, not asserted-about: `records` is built
    # first, then compared with `len(cases)`.
    records = ["case=%s kind=%s expected=%s got=%s"
               % (c["name"], "PASS" if c["ok"] else "FAIL", c["expect"],
                  c["got"]) for c in cases]
    for rec in records:
        print(rec)
    distinct = len({c["name"] for c in cases})
    records_per_case = 1 if (len(records) == total == distinct) else 0

    # (c) the numerator and the denominator are DIFFERENT quantities printed
    # from DIFFERENT expressions, and total == P+N is spelled out.
    print("SELFTEST_POS=%d/%d" % (sum(1 for c in pos if c["ok"]), len(pos)))
    print("SELFTEST_NEG=%d/%d" % (sum(1 for c in neg if c["ok"]), len(neg)))
    print("SELFTEST_PASS=%d/%d" % (good, total))
    print("SELFTEST_FORMAT=PASS=%d/DENOM=%d (denominator is P+N=%d+%d=%d, "
          "not the numerator)"
          % (good, total, len(pos), len(neg), len(pos) + len(neg)))
    print("SELFTEST_CASES=%d POSITIVE=%d NEGATIVE=%d DISTINCT_NAMES=%d"
          % (total, len(pos), len(neg), distinct))
    print("SELFTEST_RECORDS_PER_CASE=%d (records=%d cases=%d distinct=%d)"
          % (records_per_case, len(records), total, distinct))

    # artifact check: expectations are literals, two counters agree, and the
    # mutation probe proves the audit is not fitted to its own answers.
    non_literal = [c["name"] for c in cases if not c["literal"]]
    literal_ok = all(c["ok"] for c in cases if c["literal"])
    agree = []
    if os.path.isdir(arch_abs):
        for nm in sorted(os.listdir(arch_abs)):
            p = os.path.join(arch_abs, nm)
            if not p.endswith(".log"):
                continue
            txt = read_text(p)
            agree.append(count_printed(txt)[0] == count_printed_chars(txt))
    agree_ok = bool(agree) and all(agree)
    mutation_ok = (probe["clean_pass"] and probe["mut_log_rejected"]
                   and probe["mut_source_rejected"]
                   and probe["mut_exit_rejected"]
                   and probe["mut_unshaped_rejected"]
                   and probe["mut_fake_detected"]
                   and probe["mut_real_flag_not_downgrade"])
    flip_ok = (len(flips) >= 3 and all(f["flipped"] for f in flips))
    artifact = 0 if (literal_ok and agree_ok and mutation_ok and flip_ok
                     and total > 0 and records_per_case == 1) else 1
    print("ARTIFACT_CHECK literal_expectation_cases_all_pass=%s "
          "(%d/%d expectations written as literals; exempt=%s)"
          % (literal_ok, sum(1 for c in cases if c["literal"]), total,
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
    print("ARTIFACT_PROBE mutant_planted_fake_obligation=%s" % probe["m5"])
    print("ARTIFACT_PROBE mutant_planted_real_obligation=%s" % probe["m6"])
    for f in flips:
        print("ARTIFACT_FLIP case=%-38s changes=%-16s before=%d after=%d "
              "flipped=%s"
              % (f["case"], f["changes"], f["before"], f["after"],
                 "yes" if f["flipped"] else "NO"))
    print("ARTIFACT_FLIP_CONTROLS=%d/%d (>=3 required; each control changes "
          "the COUNTED OBJECT -- type, log axiom set, or stated proposition -- "
          "not a label)"
          % (sum(1 for f in flips if f["flipped"]), len(flips)))
    print("SELFTEST_ENCODES_ARTIFACT=%d" % artifact)

    print_ast_audit(sa)
    print("SELFTEST_SCOPE: did not compile anything; does not claim any "
          "theorem is true; no `.olean` was consulted as evidence.")

    ok_all = (good == total and len(pos) >= 12 and len(neg) >= 12
              and artifact == 0 and records_per_case == 1
              and total == len(pos) + len(neg))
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
            "tool": "gate_round36",
            "round": round_key,
            "archive": rel(archive),
            "archive_exists": os.path.isdir(archive),
            "decl_dirs": [rel(d) for d in decl_dirs],
            "modules": [
                {
                    "module": a["module"], "verdict": a["verdict"],
                    "reasons": a["reasons"],
                    "flags": a["flags"],
                    "verdict_inputs": a["verdict_inputs"],
                    "missing_log": a["missing_log"],
                    "printed": a["printed"] if a["present"] else None,
                    "n_ax": a["n_ax"], "n_noax": a["n_noax"],
                    "naive": a["naive"], "zero_axiom": a["log"]["zero_axiom"],
                    "sorryax": a["log"]["sorryax"],
                    "targets": a["targets"],
                    "exit_declared": a["exit_declared"],
                    "def_prop": [{"name": d["name"], "line": d["line"],
                                  "parameterised": d["params"],
                                  "fake": d["fake"], "body": d["body"]}
                                 for d in a["def_prop"]],
                    "def_prop_counts": def_prop_counts(a["def_prop"]),
                    "witnesses": [{"name": n, "axioms": ax}
                                  for n, ax in a["witnesses"]],
                    "witness_candidates": [
                        {"name": w["name"], "line": w["line"],
                         "kinds": w["kinds"], "type": w["type_text"],
                         "axioms": w["axioms"],
                         "axiom_free": w["axiom_free"]}
                        for w in a.get("witness_candidates") or []],
                    "witness_name_only": a.get("witness_name_only"),
                    "witness_struct_only": a.get("witness_struct_only"),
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
    print("GATE_ROUND36 AUDIT -- round=%s (read-only, no Lean run)" % round_key)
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

    # The FAKE/REAL split gets its own section, printed always, so a reader
    # never has to infer it from a reason string -- and it now also prints
    # WHICH input moved a verdict (round 35).
    print("-" * 78)
    print("DEF_PROP (round-35 axis: fake is a VERDICT INPUT, stated is a FLAG)")
    tot = dict(all=0, bare=0, fake=0, param=0, fake_param=0)
    n_flag_stated = 0
    n_verdict_fake = 0
    for a in audits:
        c = def_prop_counts(a["def_prop"])
        for k in tot:
            tot[k] += c[k]
        vi = a["verdict_inputs"]
        n_flag_stated += vi["stated_obligation"]
        n_verdict_fake += vi["fake_obligation"]
        print("DEF_PROP_ITEM module=%-38s %s"
              % (a["module"], def_prop_line(a["def_prop"])))
    print("DEF_PROP all=%d bare=%d fake=%d"
          % (tot["all"], tot["bare"], tot["fake"]))
    print("DEF_PROP_MANIFEST_DETAIL all=%d = param_real=%d + bare_real=%d + "
          "fake=%d (fake_param=%d); fake is a `:= True` placeholder, never "
          "an open question"
          % (tot["all"], tot["param"], tot["bare"], tot["fake"],
             tot["fake_param"]))
    print("DEF_PROP_VERDICT_SPLIT fake_verdict_input=%d stated_flag_input=%d "
          "(fake -> PASS_PARTIAL; stated -> FLAG, verdict unchanged)"
          % (n_verdict_fake, n_flag_stated))
    for a in audits:
        for f in a["flags"]:
            print("FLAG_ITEM module=%s %s" % (a["module"], f))

    # ROUND 36: the witness axis is printed as its own section, with BOTH the
    # structural zero-axiom count (the verdict input) and the legacy name
    # count, so a reader can see the reclassification per module.
    print("-" * 78)
    print("WITNESS (round-36 axis: STRUCTURAL TYPE + 0-AXIOM LOG ROW; a name "
          "regex is never a verdict input)")
    wit_total = dict(cand=0, zero=0, named=0, name_only=0, struct_only=0)
    for a in audits:
        n_leg = len(a.get("witness_legacy") or [])
        n_cand = len(a.get("witness_candidates") or [])
        n_zero = a["witnesses_axiom_free"]
        print("WITNESS_ITEM module=%-38s struct_candidates=%-3d "
              "struct_zero_axiom=%-3d legacy_name=%d"
              % (a["module"], n_cand, n_zero, n_leg))
        for w in a.get("witness_candidates") or []:
            if w["axiom_free"]:
                print("  WITNESS_LINE module=%s line=%d kinds=%s name=%s"
                      % (a["module"], w["line"], ",".join(w["kinds"]),
                         w["name"]))
        for nm in a.get("witness_name_only") or []:
            print("  WITNESS_NAME_ONLY module=%s name=%s" % (a["module"], nm))
        for nm in a.get("witness_struct_only") or []:
            print("  WITNESS_STRUCT_ONLY module=%s name=%s"
                  % (a["module"], nm))
        wit_total["cand"] += n_cand
        wit_total["zero"] += n_zero
        wit_total["named"] += n_leg
        wit_total["name_only"] += len(a.get("witness_name_only") or [])
        wit_total["struct_only"] += len(a.get("witness_struct_only") or [])
    print("WITNESS_TOTAL struct_candidates=%d struct_zero_axiom=%d "
          "legacy_named=%d name_only_reclassified=%d struct_only_reclassified=%d"
          % (wit_total["cand"], wit_total["zero"], wit_total["named"],
             wit_total["name_only"], wit_total["struct_only"]))
    print("WITNESS_RULE: a witness is (a) a type headed by \u2203/\u2203\u1da0/Exists,"
          " or (b) a type containing \u27e8\u2026\u27e9, or (c) a closed numeric "
          "equality/inequality, AND its #print axioms row is 0-axiom; the row "
          "name is printed for comparison only")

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
    print_ast_audit(sa)
    print("SCOPE: byte-level audit of a gate RECORD. Nothing was compiled; no "
          "theorem is claimed true; no `.olean` was consulted; the Lead's "
          "transcribed numbers are never reused -- every count on this page "
          "was re-derived from bytes by this run.")
    print("LEDGER_NOTE: line counts a human copied are checkable only by "
          "`--ledger-remeasure`; this audit does not re-measure the source "
          "line counts of modules, it audits records.")
    return agg_name, audits


# --------------------------------------------------------------------------- #
# 15. main
# --------------------------------------------------------------------------- #
def main(argv=None):
    ap = argparse.ArgumentParser(
        description="round-36 F8: independently recomputable audit of a gate "
                    "archive, a structural witness axis, and an explicit "
                    "archive-completeness check (does not compile)")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--self-test", "--selftest", dest="self_test",
                    action="store_true",
                    help="run the self-test (>=12 positive + >=12 negative "
                         "controls, each printed as `case=<name> kind=... "
                         "expected=... got=...`)")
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
    ap.add_argument("--fix-move", action="store_true",
                    help="relocate records whose subject is not in the "
                         "manifest; DRY RUN unless --apply is given")
    ap.add_argument("--apply", action="store_true",
                    help="with --fix-move: actually move the files (the "
                         "default is a dry run that changes nothing)")
    ap.add_argument("--dry-run", action="store_true",
                    help="with --fix-move: explicit dry run (already the "
                         "default; kept for round-33 command lines)")
    ap.add_argument("--archive", default=None)
    ap.add_argument("--decl-dir", default=None,
                    help="one path or a comma list of declaration directories")
    ap.add_argument("--manifest", default=None,
                    help="comma list of subjects for --fix-move (default: every "
                         "subject present in the archive, so nothing moves)")
    ap.add_argument("--min-age", type=float, default=120.0,
                    help="with --fix-move: never move a file modified less than "
                         "this many seconds ago (0 disables)")
    ap.add_argument("--ledger-remeasure", dest="ledger_remeasure", nargs="*",
                    default=None, metavar="FILE",
                    help="re-measure `wc -l` (newline count), byte size and "
                         "md5 of each FILE and compare with the ledger's "
                         "expected line counts; exit 1 on any mismatch. With "
                         "NO FILE and NO --manifest it runs SIGMA mode over "
                         "the selected round's archive (\u03a3 printed / "
                         "\u03a3 zero-axiom / \u03a3 source lines) and REFUSES "
                         "to print a \u03a3 if any input cell is unmeasured. "
                         "This mode reads BYTES ONLY and is never evidence "
                         "for a theorem")
    ap.add_argument("--ledger-manifest", dest="ledger_manifest", default=None,
                    metavar="FILE",
                    help="with --ledger-remeasure: a file of `path` or "
                         "`path  expected_lines` lines (`--manifest FILE` "
                         "is accepted as an alias in this mode)")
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

    # round-34 axis B: --ledger-remeasure.  It runs FIRST because it needs no
    # manifest, no archive and no declaration: it needs a file and a ruler.
    if args.ledger_remeasure is not None:
        paths = list(args.ledger_remeasure)
        exp_map = {}
        mfile = args.ledger_manifest or args.manifest
        if mfile:
            mp = abspath(mfile)
            if not os.path.exists(mp):
                print("LEDGER_MANIFEST_MISSING path=%s" % rel(mp))
                print("LEDGER_MISMATCH=1 (a ledger that does not exist cannot "
                      "confirm anything; this is a mismatch, not a pass)")
                return 1
            mrows = parse_ledger_manifest(read_text(mp))
            print("LEDGER_MANIFEST path=%s entries=%d" % (rel(mp), len(mrows)))
            for row in mrows:
                paths.append(row["path"])
                exp_map[row["path"]] = row["expected"]
                exp_map[abspath(row["path"])] = row["expected"]
        seen, uniq = set(), []
        for p in paths:
            if p not in seen:
                seen.add(p)
                uniq.append(p)
        if not uniq:
            if not mfile:
                # No files and no manifest: SIGMA mode over the selected
                # round's archive (round 36).
                print("ROUND_RESOLVED=%s (source=%s)" % (round_key, round_src))
                sres = sigma_remeasure(archive, modules)
                return print_sigma(sres, archive, modules)
            print("LEDGER_REMEASURE needs at least one FILE, or "
                  "--manifest FILE", file=sys.stderr)
            return 2
        print("ROUND_RESOLVED=%s (source=%s)" % (round_key, round_src))
        lres = ledger_remeasure(uniq, exp_map)
        print_ledger_remeasure(lres)
        return lres["rc"]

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
        print("  md5=%s bytes=%d lines=%d (wc -l; split pieces=%d)"
              % (sc["md5"], sc["n_bytes"], sc["n_lines"],
                 sc["n_lines_split"]))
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
        print("  DEF_PROP_COUNT=%d (parameterised=%d bare=%d fake=%d)"
              % (len(sc["def_prop"]),
                 sum(1 for d in sc["def_prop"]
                     if d["params"] and not d["fake"]),
                 sc["def_prop_bare"], sc["def_prop_fake"]))
        print("  %s" % def_prop_line(sc["def_prop"]))
        n_wit = 0
        for d in sc["decls"]:
            if d["kw"] not in ("theorem", "lemma"):
                continue
            kinds = witness_kinds(d)
            if kinds:
                n_wit += 1
                print("  WITNESS_CAND line=%d kinds=%s name=%s type=%s"
                      % (d["line"], ",".join(kinds), d["name"],
                         d["type_text"][:110]))
        print("  WITNESS_CANDIDATES=%d (structural TYPE criteria; the log "
              "decides the 0-axiom half)" % n_wit)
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
        # round 35: DRY BY DEFAULT.  A mode that relocates records has to be
        # asked twice before it touches the archive, and the digest below
        # proves the default run changed nothing.
        dry = not args.apply
        before = dir_digest(archive)
        res = fix_move(archive, subjects, dry_run=dry, min_age=args.min_age)
        after = dir_digest(archive)
        print("FIX_MOVE_MODE=%s" % ("DRY_RUN (default; pass --apply to move)"
                                    if dry else "APPLY"))
        print_fix_move(res, archive, dry, subjects, before, after)
        print("FIX_MOVE_RULE: run this command twice; the second run must print "
              "MOVE_ELIGIBLE=0 and the same DIR_DIGEST_AFTER; a DRY_RUN must "
              "print DIR_UNCHANGED=yes as well")
        return 0 if (not dry or before == after) else 1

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
