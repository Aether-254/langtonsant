# Audit v2.3 delta manifest — v2.2 baseline

Generated `2026-12-09 17:16:29 ` by the **Lead**, locally, with no delegate (provider outage window).

## Canonical baseline: Audit **v2.2** (Lead independently re-ran it, `EXIT=0`, 118.1 s)

- modules audited **291** (`246` v2.1 + `45` new)
- lines **185,002**
- theorems swept **7,786 / 7,786** (100.0%)
- completely axiom-free **1,737**; breakdown `{'(none)': 1737, 'Classical.choice': 2285, 'Quot.sound': 5761, 'propext': 6048}`
- forbidden axioms `[]`; backdoor code hits `0`
- source fingerprint `58fd0532748c61c6…` (identical before/after)
- verdict **PASS**, failures `[]`

## Proposed `NEW_IN_V23` — 17 modules, all Lead-gated local `EXIT=0`

Criterion: candidate `.lean` outside the frozen 291, not in quarantine, with `mtime(.olean) >= mtime(.lean)`, zero forbidden tokens **in code** (comments stripped), and ≥1 `#print axioms`.

| # | front dir | module | lines | `#print axioms` | bytes |
|---:|---|---|---:|---:|---:|
| 1 | `persist-a-width` | `A281WidthOneHundredSixtyAndOneHundredSixtyTwo` | 887 | 75 | 45,502 |
| 2 | `persist-a-width` | `A282WidthOneHundredSixtyFourAndOneHundredSixtySix` | 887 | 75 | 46,089 |
| 3 | `persist-a-width` | `A283WidthOneHundredSixtyEightAndOneHundredTwenty` | 1003 | 68 | 48,843 |
| 4 | `persist-b` | `S72LayerTableSpanEightGate` | 769 | 20 | 38,736 |
| 5 | `persist-b` | `S73LayerTableSpanParityAndGapFiveReduction` | 347 | 13 | 17,162 |
| 6 | `persist-b` | `S74LayerTableGapFiveParityMaster` | 309 | 11 | 14,782 |
| 7 | `persist-bprime` | `BP103M3HighwayWitness` | 129 | 3 | 5,747 |
| 8 | `persist-bprime` | `BP128GapThreeBranch3B6BottomSheetKill` | 686 | 9 | 32,729 |
| 9 | `persist-bprime` | `BP130GapThreeBranch3B6BlackVFinalKill` | 833 | 7 | 36,067 |
| 10 | `persist-c` | `Round122RankTwentyThreeAndFourEdgeDeficit` | 957 | 60 | 47,984 |
| 11 | `persist-c` | `Round123RankTwentyFourAndFiveEdgeDeficit` | 1116 | 55 | 56,161 |
| 12 | `persist-c` | `Round124RUsedUpToThreeWindowGate` | 427 | 22 | 19,359 |
| 13 | `persist-d` | `Structural82LowerHalfR5FullLinear` | 2621 | 86 | 120,493 |
| 14 | `persist-d` | `Structural83LowerHalfR6FullLinear` | 293 | 21 | 13,057 |
| 15 | `persist-d` | `Structural84LowerHalfR6EvenB` | 167 | 10 | 8,025 |
| 16 | `persist-d` | `Structural84LowerHalfR6EvenFullLinear` | 3217 | 44 | 158,878 |
| 17 | `persist-d` | `Structural85LowerHalfR7FullLinear` | 3120 | 38 | 177,967 |

**Total: 17 modules.** Line/print totals: 17,768 lines, 617 `#print axioms`.

## Excluded candidates

### No `.olean` at all — **never compiled**, so no kernel check of any kind exists (95 files)

Many are scratch/probe/axiom-check files that must **not** enter an audit set. The ones that look like real frontier modules are listed first and need a Lead gate before any v2.3 claim:

**Frontier-looking, ungated:**

- `A211QuotientPotential`
- `A212BalancedCertificate`
- `A213OccurrenceBridge`
- `A215HierarchicalCertificate`
- `A216ForcedTight`
- `A217AffineOrder`
- `A218RealRankOrder`
- `A219Extract`
- `A220PortWalk`
- `A221QuadEta`
- `BP113AllSlopesEighteenLeP`
- `BP131PortVoltageLowerBounds`
- `BP132GapFourUnconditionalMaster`
- `BP90BranchAResidualWhiteC0Kill`
- `BP93BranchAWhiteC0Kill`
- `CaseI77FifthFamilyLinearExcessV2`
- `CaseI77SixthFamilyLinearExcess`
- `CaseI78SeventhFamilyLinearExcess`
- `CaseI79FourteenthFamilyLinearExcess`
- `Round125RUsedUpToThreeRankFourGate`
- `Round125ThreeWayConservationSharpness`
- `Round62Core`
- `Round64Counter`
- `Round65Core`
- `Round65Covering`
- `Round66Primitive44`
- `Round69Confined`
- `Round69Rank`
- `Round70Escape`
- `Round71NonThetaConfined`
- `Round72Rank2Unified`
- `Round73GlobalR2`
- `S42`
- `S42_probe`
- `S43`
- `S43_probe`
- `S44`
- `S44_probe`
- `S45`
- `S46Struct`
- `S47Sum`
- `S48Bridge`
- `Structural34Tables`
- `Structural35Q2`
- `Structural36Q3`
- `Structural37Q4`
- `Structural38Q5`
- `Structural38Q5A`
- `Structural63LowerHalfR1Excess`
- `Structural72LowerHalfNearB`

**Scratch / probe / axiomcheck / test — keep out of the audit set:**

`AxiomCheck29`, `AxiomCheck30`, `AxiomCheck31`, `AxiomCheck32`, `AxiomCheck62`, `AxiomCheck63`, `AxiomCheck64`, `AxiomCheck65`, `AxiomCheck66`, `AxiomCheck67`, `part3`, `part4`, `part5`, `part6`, `probe44`, `probe44b`, `probe44c`, `probe44d`, `probe44e`, `probe_rank12`, `r33_gap_axiomcheck`, `r33_pot_axioms`, `r34_q1_axioms`, `r34_tables_axioms`, `r34_tables_sigs`, `r35_a3b_axioms`, `r35_a3b_sigs`, `r38_q5_axioms`, `r68_chord_axioms`, `r68_theta_axioms`, `r69_conf_axioms`, `r69_non_theta_axioms`, `r70_escape_axioms`, `r70_escape_sigs`, `r71_sigs`, `r72_sigs`, `s125_probe`, `s125_probe2`, `t`, `t1`, `t2`, `t3`, `t64`, `test_y5all`, `zz`

### Stale `.olean`: 0 — none.

### Forbidden token in **code**: 0 — none.

## Quarantine (must never enter any audit set)

- `CaseI75FourthFamilyLinearExcess.lean` — **294,063 B**
- `CaseI76FifthFamilyLinearExcess.lean` — **397,062 B**
- `CaseI78ThirteenthFamilyExcess.lean` — **139,436 B**

Verified: none of these names appears in the v2.2 `build_order`.

## Known traps for the v2.3 author

1. **Freshness must be checked AFTER the last delegate on that file finished.** Two gate-and-rewrite races in one hour: `S72` (gated `16:04` version, rewritten `16:30`) and `BP130` (gated `16:27`, rewritten `16:32`). An `.olean` older than its `.lean` is a **stale accept**.
2. **A delegate may gate without `-o`** and report a PASS with **no `.olean` at all** — `A283` did exactly this. A PASS without a fresh `.olean` is not a PASS.
3. **A compile error makes Lean inject `sorryAx` via error recovery**, so `#print axioms` prints `sorryAx` on a *failed* build. Confirm `EXIT=0` before believing any axiom line. This is how `BP130` was first mis-read.
4. **Audit timestamps are local `+0800`; the Daytona logs are UTC.**
5. **Line counts are snapshots.** v2.1 `155,125` → disk `155,165` (delta = `BP102GapThreeUnconditional` edited 10 min after the audit closed); v2.2 `185,002` will drift the same way.
6. **Do not trust the live report files in `audit-v22/`** — concurrent threads rewrite them. Trust the `.pass2.*` / `.pass3.*` snapshots.
