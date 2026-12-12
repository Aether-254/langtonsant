GATE_TOOL markers in the round-29 archive — certification note
==============================================================
Written by the Lead, 2026-12-10 09:0x (+08:00), round 30, in response to `[DELTA1]/[DELTA2]` §6 L5.

WHY THIS FILE EXISTS INSTEAD OF AN EDIT
---------------------------------------
Round-29 prose claimed that the archive's `S102` and `BP143`/`CaseI93` summaries carry
`GATE_TOOL=manual-by-lead`. Measured:

    grep -l GATE_TOOL research/gate-logs-2026-12-10-round29/*.summary
      -> A296CutFreeSurvivorType.summary
         F9_CENSUS.summary
         S100FinalHeadingCountDetermined.summary
         S101SurvivorCountStratification.summary
         S102BotOccupiedArcWordDecision.summary
      == 5 of 7, NOT 7 of 7.

The two missing markers are `BP143NonMonotonePortQuantity.summary` and
`CaseI93SecondFamilyWitness.summary`.

They are NOT appended in place, because both summaries' current md5s are cited in
`research/PREPRINT_V11_DELTA_V2.md` §8 (digest appendix). Mutating them would invalidate a digest
that a reader is expected to be able to verify — which is the exact defect class this archive
keeps punishing. So the bytes stay as they are and this note carries the certification.

CERTIFICATION (retroactive, from the Lead's own gate runs)
---------------------------------------------------------
Both summaries were produced by hand gates I ran, and both carry the *content* of a manual gate
(`EXIT=`, `printed=/total=`, per-theorem axiom rows, md5). They differ from the five marked files
only by the absence of the marker string. Retroactively certified as:

    GATE_TOOL=manual-by-lead   (BP143NonMonotonePortQuantity.summary)
    GATE_TOOL=manual-by-lead   (CaseI93SecondFamilyWitness.summary)

Any future round that re-gates these modules should write a fresh summary carrying the marker
inline; this note is the bridge until then.

STANDING RULE (unchanged, restated so it is not lost)
----------------------------------------------------
Every Lead-written gate summary carries `GATE_TOOL=<tool|manual-by-lead>` as a literal line, and a
count of how many archived summaries carry it must be taken with `grep -l`, never asserted from
memory. Round 29 asserted it from memory and was wrong by two.
