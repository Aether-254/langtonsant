# Round-34 gate archive (2026-12-10)

Created by the Lead at 12:50 (+08:00) *before* dispatch, so round 34 cannot repeat
the round-32 archive gap (round 32 shipped deliverables with no per-module logs;
`gate_round33.py --archive-check` reported `MISSING_LOG=7` for it).

Every round-34 lane writes `<Module>.lean.log` (full compiler stdout/stderr) and
`<Module>.summary` here. Expected files, by lane:

| Lane | Module |
| :-: | :--- |
| P1 | `A304CutFreeClosedFormEight.lean.log` |
| P2 | `A304bCutFreeTransferMatrix.lean.log` |
| P3 | `A305CutFreeEqualityRegion.lean.log` |
| P4 | `S112CandidateGeomResidueZeroCriterion.lean.log` |
| P5 | `BP148PortVoltageFiberCardinality.lean.log` |
| P6 | `Round144RankUsedLadderSixSevenEight.lean.log` |
| P7 | `CaseI98Family19ClauseTable.lean.log` |

F8/F9/F10 are tools and prose; their evidence is their own self-test stdout
pasted into `research/GATE_TOOL_ROUND34.md`, `research/F9_ROUND34.md`, and the
Σ appendix of `research/PREPRINT_V11_DELTA_V6.md`.

A missing log is recorded as `MISSING_LOG=<n>`, never backfilled.
