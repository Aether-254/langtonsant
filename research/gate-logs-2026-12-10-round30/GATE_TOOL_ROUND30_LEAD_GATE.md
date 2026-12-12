gate_round30.py -- Lead gate, round 30 (lane F8)
================================================
GATE_TOOL=manual-by-lead   (a hand gate OF a gate tool)
scripts/gate_round30.py       md5 1bef5151dde4716c552a804e732f8230   2477 lines
research/GATE_TOOL_ROUND30.md md5 f85362fb8ad1ba91f300ea2615fe7269    425 lines
round-29 archives unchanged:  gate_round29.py 05ddac19...,  GATE_TOOL_ROUND29.md e03da50a...

VERDICT: PASS_PARTIAL
---------------------
Everything the lane claimed, I re-ran. One defect it did not name, and it is of the class it
exists to catch.

RAN BY ME
---------
1. `--selftest`  -> SELFTEST_PASS=50/44 (positive=50/50, negative=44/44, total=94, failed=0),
   AST_AUDIT_OK=yes sanctioned=1 outside=0 (the single subprocess.run at l.1381, gate_one),
   SELFTEST_ENCODES_ARTIFACT=0, REGRESSION_CASES naming `s102_decides` and `BotFluxOccupied`.
2. The thirteen round-29 modules, `--expect-absent`: byte-identical verdict table to round 29,
   including the two that matter -- S102 = PASS_PARTIAL with `s102_decides` named as the
   unprinted `def:Prop`, and S96 = PASS_PARTIAL 0/2 -- and the aggregate now prints
   `AGGREGATE_PARTITION: all_pass=7 partial=4 rejected=2 failed=0 missing=0` with
   `GATE_VERDICT=REJECTED_PRESENT`. Round 29 printed `FAIL` for this same table. That is the
   round-29 wart fixed, and the four names are the right four.
3. The five real round-30 modules -> ALL five `PASS`, aggregate `ALL_PASS`, 0 missing.
4. `--stale` on the live round-29 archive -> stale=0, and the archive still holds its 18 entries
   with no `*.STALE.*` file created. Read-only default held.
5. `--fix-move` on a /tmp copy -> run 1 `stale=1 moved=1 BYTES_PRESERVED=yes`; run 2
   `stale=0 moved=0 quarantined=1` ("already moved out of the stale set, never re-moved").
   Idempotence is real, not asserted.

THE TWO ROUND-29 RULINGS, TESTED ON THIS LEAN (4.36.0), NOT QUOTED
------------------------------------------------------------------
* `private theorem hidden : True` -> both `#print axioms hidden` and `#print axioms «hidden»`
  print `'_private._stdin.0.hidden' does not depend on any axioms`. So the round-28 statement
  that private declarations are unaddressable by `#print axioms` is FALSE in-module, and the
  reason withdrawal (rule kept, justification replaced) is correct.
* `private lemma hidden2 : True` -> `error: unexpected identifier; expected 'abbrev', 'axiom',
  ..., 'theorem' or 'variable'`. `lemma` is not in the modifier list at all on this toolchain,
  so the claim is true and it is a syntax fact, not a policy.

THE DEFECT I FOUND, WHICH THE TOOL DID NOT REPORT
--------------------------------------------------
`--expect-absent` carries a SIX-NAME TABLE OF FABRICATED FILENAMES:

    S103BotLayerFluxWitness        (real: S103SurvivorPopcountParity)
    S104SubwordTransport           (real: S104TraceDriftConcatSplit)
    S105ResidualFluxBudget         (real: S105BotPhaseWordIndependence)
    BP144NonMonotoneMonotoneGap    (real: BP144TurnAnglePopcountIdentity)
    A297CutFreeRankDefect          (real: A297CutFreeDensityThreePoints)
    Round140RankOneOddSeparationGate

Five of the six do not exist and never will; the modules they name ARE on disk under their real
names. My brief gave the lane only the prefixes `S103`/`S104`/`S105`/`BP144`/`A297`/`Round140`
and it completed them by pattern instead of asking. So the tool will report `MISSING=5` forever
while the work is present -- the exact failure mode this campaign has caught three times
(a selector that encodes a guess). It is `SELFTEST_ENCODES_ARTIFACT` relocated into a
filename table, which is why the existing self-test could not see it.

I did NOT edit the table: the tool's md5 is cited inside its own doc, and changing the bytes would
invalidate a digest a reader is meant to verify -- the same reasoning as the round-29
GATE_TOOL marker note. Round 31's F8 must replace the table by COPYING the six paths from the
dispatch table (they are written out above) and adding a self-test that asserts every
`--expect-absent` path is either present-with-that-exact-name or explicitly listed as not-yet-
dispatched.

WHY THIS IS PASS_PARTIAL AND NOT PASS
-------------------------------------
The four obligations I dispatched are met and tested: four-name aggregate (fixed, verified on the
real table), structural parameterised-`def:Prop` detection with the two fixed regression cases
(matches my own corrected finding on S102 without being told), the private-reason withdrawal
(tested by me on this toolchain), and idempotent `--fix-move` (tested twice, bytes preserved).
The deficit is one data table -- small, but exactly the kind of small that survives rounds because
it never fails loudly.

BOUNDARY, RESTATED BECAUSE IT IS THE TOOL'S OWN
-----------------------------------------------
On S105 the tool says `PASS` while my gate says `PASS_PARTIAL`, and both are correct: the tool
checks coverage (11/11, 0 private, 0 `def:Prop`, no forbidden token), and cannot see that the
headline theorem is `unfold; rw`-definitional. `PASS` here means "the kernel accepted these bytes
at this md5 with these axiom rows and a print row for every theorem and every `def:Prop`" -- it
cannot see a false theorem, a theorem that was never written, a stale imported `.olean`, or a
definitional restatement. That boundary is the reason a Lead gate exists on top of this tool.
