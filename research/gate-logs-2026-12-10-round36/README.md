# Round-36 gate archive (2026-12-10)

Created by the Lead at 14:53 (+08:00), a few minutes **after** dispatch this round
(rounds 30–35 created theirs before; recorded as a deviation, not smoothed over).
Content is unchanged by the deviation: the expected-file list was fixed by the briefs.

Every round-36 Lean lane writes `<Module>.lean.log` (full compiler stdout/stderr)
and `<Module>.summary` here. Expected files, by lane:

| Lane | Module |
| :-: | :--- |
| P1 | `A308CutFreeLOneMinimalRefutation.lean.log` |
| P2 | `Round146RankUsedPrefixLadder.lean.log` |
| P3 | `A309CutFreeEightObstruction.lean.log` |
| P4 | `BP150VoltageHalfMassIdentity.lean.log` |
| P5 | `CaseI101Family19Band23KernelSweep.lean.log` |
| P6 | `Round147UnicyclicRankOneWindow.lean.log` |
| P7 | `CaseI102Family18Band1Assembly.lean.log` |

F8/F9/F10 are tools and prose; their evidence is their own self-test stdout pasted
into `research/GATE_TOOL_ROUND36.md`, `research/F9_ROUND36.md`, and the Sigma
appendix of `research/PREPRINT_V11_DELTA_V8.md`.

A missing log is recorded as `MISSING_LOG=<n>`, never backfilled.

## Entry state at 14:49 (measured, not recalled)

- Round 35 closed **10/10 PASS**; `git log` head `32874e2`, tag `v0.3.0-2026-12-10`.
- `find . -name '*.lean' -newermt '2026-12-10 14:27'` → **empty**, so this wake's gate
  step had **no candidate to accept and none to reject**. Nothing is counted as new.
- All seven round-35 module md5s re-hashed and unchanged:
  `A306 2b3bc637…`, `A307 b6b06d29…`, `S113 25adef0a…`, `Round145 fb72ed8a…`,
  `CaseI99 6781571f…`, `CaseI100 ceb8a046…`, `BP149 c6609c16…`.
- Publication re-verified **live** this wake, not recalled from the closeout:
  `zenodo.org/api/records/25035696` → `doi 10.5281/zenodo.25035696`,
  `version v0.3.0-2026-12-10`, `created 2026-12-10T06:15:02Z`;
  `gh release view v0.3.0-2026-12-10` → `isDraft=false isPrerelease=false
  publishedAt=2026-12-10T06:14:57Z`.
- Lead's own Σ re-check of the round-35 closeout table (the round with the
  `Σ 2,807+` incident): lines `269+753+195+395+911+351+976 = 3850`,
  theorems `8+43+7+19+99+19+42 = 237`, zero-axiom `1+14+3+12+95+5+10 = 140`.
  All three agree with the closeout; **no cell was `—`**, so the `Σ` was legal
  under the round-35 forward rule.
