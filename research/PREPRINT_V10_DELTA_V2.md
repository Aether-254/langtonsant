# Preprint v10 — delta v2 (written against canonical Audit v2.3)

**Status: DRAFT. Not published, not tagged, not released, not on Zenodo.** Written 2026-12-09 after Audit v2.3 became canonical; supersedes `research/PREPRINT_V10_DELTA_DRAFT.md` (18:05, retained unchanged). No `.lean` file edited; no `lean`, `lake build`, or `pdflatex` run; no quarantine file touched.

**Source key.** `[A]` = `scratch-codex/audit-v23/{audit_v23_report.json, AUDIT_V23_REPORT.md, RECONCILIATION.md}`. `[C]` = `research/CAMPAIGN_STATE.md` (by section letter). `[G]` = `research/gate-logs-2026-12-09.txt`. `[M]` = the named module; line counts are read-only `wc -l`. `[D]` = `research/daytona-2026-12-08/{sweep_results.log, sat_results.log, DAYTONA_CROSSCHECK_2026-12-09.md}`. Gate-log records are identified as such; anything untraceable is **UNVERIFIED**.

## 1. Canonical aggregate — Audit v2.3

**The only quotable aggregate is Audit v2.3**, Lead-independently re-run: `verdict=PASS`, `exit=0`, `700.3 s`; delegate and Lead runs are byte-identical `[A]`.

| metric | v2.3 | v2.2 canonical | delta |
| :--- | ---: | ---: | ---: |
| modules | **317** | 291 | **+26** |
| lines | **208,910** | 185,002 | **+23,908** |
| theorems swept | **8,570 / 8,570** (100.0 %) | 7,786 / 7,786 | **+784** |
| completely axiom-free | **1,946** | 1,737 | **+209** |
| forbidden axioms / backdoor hits / freshness gaps / namespace mismatches | **0 / 0 / 0 / 0** | 0 / 0 / 0 / 0 | 0 |

Axiom multiset: `(none) 1,946`, `propext 6,623`, `Quot.sound 6,283`, `Classical.choice 2,502`. No `sorryAx`, `Lean.ofReduceBool`, or `ofReduceBool` in the sweep `[A]`. Also: **24 disclosed `opaque`** (8 each in `CaseI71`/`CaseI72`/`CaseI73`); **13 cross-file redeclarations = 7 baseline + 6 new**, all 6 between `Round125RUsedUpToThreeRankFourGate` and `Round125RankFourFiniteWindowGate` (2 identical, 4 differing); name regression `7,779 → 8,557` unique names with `only_in_v22 = []`, `unexplained_only_in_v23 = []`; `S72`/`S73` declare **16 / 12** theorem-lemmas (the `20 / 13` log counts include proposition-valued `def`s) `[A]`.

**Scope limit.** The 18 modules in §3 were Lead-gated after the v2.3 snapshot (`generated 2026-12-09T18:28:48`). They are **not** in the 317; never add their lines/theorems/axiom-free counts to `208,910 / 8,570 / 1,946`. No v2.4 aggregate exists.

## 2. Five mandatory corrections — read before quoting any earlier sentence

### CORRECTION 1 — the undirected multiplicity cap is not 3, and is not rank-independent. REFUTED.

`Round126MultCapThreeRefutation` is kernel-checked, **11/11 declarations completely axiom-free**, 0 `Classical.choice`, 223 lines, `EXIT=0` `[C §Q; M]`. It proves `undirected_cap_three_not_universal` and `undMult_five_attained`:

| rank | board (black cells) | `N` | `rUsedUpTo` | edge | `undMult` |
| ---: | :--- | ---: | ---: | :--- | ---: |
| 4 | `{(-1,-1), (-1,0), (0,0)}` | 21 | 4 | `{(-1,0),(0,0)}` | **4** |
| 5 | `{(-2,0), (-2,1), (-1,1)}` | 26 | 5 | `{(-1,0),(-1,1)}` | **4** |
| 6 | `{(-1,-1), (-1,2), (0,2)}` | 37 | 6 | `{(-1,0),(0,0)}` | **5** |

The earlier "sharp constant 3" was a property of four reference boards, not a law. This does **not** damage `Round125`: its envelope `undMult ≤ rUsedUpTo + 1` has slack 1, 2, 2 on these witnesses and is never violated `[C §F; M]`.

### CORRECTION 2 — `RankCapThree r` is FALSE for every `r ≥ 3`.

`Round127RankCapFourRefuted` proves `rankCapThree_four_false : ¬ RankCapThree 4`, the explicit existential `rankCapThree_four_false'`, and `rankCapThree_false_of_ge_four : 4 ≤ r → ¬ RankCapThree r`. **4 of 8 declarations are axiom-free**, including all three.

**SHARPENED LATER THE SAME DAY (supersedes the `≥ 4` threshold).** `Round130RankThreeRefuted` proves `rankCapThree_three_false : ¬ RankCapThree 3` (**axiom-free**, plain kernel `decide`, no `native_decide`) and `rankCapThree_false_of_ge_three : 3 ≤ r → ¬ RankCapThree r`. So the ladder dies from **`r = 3`**, and `Round127`'s `≥ 4` statement was *one rank short of sharp* rather than wrong. Minimal witness, kernel-checked: board black exactly on `{(0,1),(1,0),(3,0),(3,1)}`, `N = 22`, pair `{(1,0),(1,1)}`, `rUsedUpTo = 3`, `undMult = 4` (directed split `4/0`; 8-tuple `V=14 E=16 rank=3 revisit=6 land=13 qUsed=3`; window `[20,25]`) `[C §CJ, §CM]`. `Round130` also ships a negative control: asserting `rUsedUpTo = 4` on the same board fails `decide`, so the reduction is not vacuous.

Honest survivors: `RankCapThree 0` is **true**; the rank-2 **dominated** class (`revisitCount ≤ rUsedUpTo`, `rUsedUpTo ≤ 2`) gives `undMult ≤ 3`; and `N ≤ 12 ⟹ undMult ≤ 3` holds for all boards/ranks. **`RankCapThree 1` and `RankCapThree 2` are NOT theorems** — `1` merely survives a finite census of every board with ≤ 3 black cells, and `2` holds only inside the dominated class. A finite census cannot prove a `∀`.

**Stale label to ignore.** `Round126RankIndependentMultCapThree` still has `def rankFourUndirectedCapThreeConjecture : Prop := RankCapThree 4` labelled "CONJECTURE (OPEN)". It is refuted by `Round126R`/`Round127`; it is a proposition definition, not a theorem, and must not be cited as open `[M Round126RankIndependentMultCapThree.lean:193-204]`.

### CORRECTION 3 — Front A is a PARITY LAW, not a monotone ladder.

`A284` proves `scheme_closes_iff_even (M : Int) : (∃ B, SC M B) ↔ ∃ m : Nat, M = 2 * m` and `scheme_closes_iff_even_halfWidth (M : Nat) : (∃ B, SC (M : Int) B) ↔ M % 2 = 0`. Thus `n = 2M` closes iff `4 ∣ n`. **`n = 170` (`M = 85`) is OBSTRUCTED** (`no_spinCompatible_eightyFive`); **`n = 172` (`M = 86`) is REALIZED** (`fortyThreeFold4`). `A285`: `174` obstructed (`no_spinCompatible_eightySeven`), `176` realized (`fortyFourFold4`), `178` obstructed (`no_spinCompatible_eightyNine`), `180` realized (`fortyFiveFold4`) `[C §§T, AF; M]`.

The phrase "ladder closed 142 → 168" is wrong without the `M`-even qualifier. Correct: **the range 142–180 is classified, realized exactly at `n ≡ 0 (mod 4)`, obstructed at `n ≡ 2 (mod 4)`.** Do not write "all even `n` are closed." A284/A285 carry **0 `Classical.choice`** (Lead grep on gate logs) `[C §§T, AF]`.

### CORRECTION 4 — `BP135`'s port-voltage sharpness is ARITHMETIC-ONLY.

Under `ConsistentWord P w` and `wordDrift P w = diagDrift m`, `BP135` proves `slack = 0 ↔ v_N ∈ {k + ⌊m/2⌋, k + ⌈m/2⌉}` both ways (`tight_criterion`, `slack_zero_iff_vN_midpoint`, `attainment`, `converse`) `[M BP135]`. But the attaining class is inhabited only by an **abstract port system** (`witness_slack_zero_abstract`: `k=2`, `m=2`, `N=5`, loads `(5,7,7,5)`, `v=(3,3,1,1)`). The only certified `Nat → Bool` consistent diagonal word in the repository (the standard 104-step highway) has `v_N = 3`, both midpoints `4`, slack `1` (`standard_base_slack_one`); it attains the parity-sharpened bound, not `slack = 0` `[C §AL; M]`.

**No sentence may claim "the bound is attained by a highway."** Correct: *the bound is sharp as an arithmetic law; whether any genuine periodic word realizes the extremal class is open.*

### CORRECTION 5 — `S77` supersedes `BP74`'s off-span-6 period bound.

`S77` proves `4 * m + 16 ≤ P` **unconditionally for every `span ≠ 6`** under the standing diagonal-highway hypotheses (`0 < m`, `ConsistentWord`, drift `(m,-m)`, no residual escape) (`s77_period_lower_bound_span_ne_six`) `[C §V; M S77]`. This is strictly stronger than `BP74`'s `4m+4` and its odd-`m` `4m+6` off span 6 `[M BP74:295-307]`. On `span = 6`, the bound is `4m+16 ≤ P ∨ ResidualGapThree` (`S76.s76_span_six_period_lower_bound`); span 6 is the single escape `[C §M]`.

## 3. Post-v2.3 modules — **Lead-gated individually, NOT in the canonical audit set**

The brief says "17"; its enumeration and `CAMPAIGN_STATE.md §BO` contain **18**. All 18 are listed. Every row was Lead-gated on exact current bytes with `EXIT=0`; `prints/free` are Lead records `[C §§I-Y, AP-AU, BF; G]`. Lines are `wc -l [M]`. Do **not** sum this table into §1.

| # | Module | Front | lines | prints/free | Status / claim |
|---:|---|:-:|---:|---:|:---|
| 1 | `Structural87LowerHalfR7OddFullParametric` | D | 198 | 12/0 | Arithmetic scaffolding; does **not** prove `lower_half_r7_odd_full_linear_excess` |
| 2 | `Structural88LowerHalfR7BandOne` | D | 1,285 | 35/8 | Band `b ≡ 1 (mod 14)` **CLOSED**: `2a+b−2 ≤ H`; 7 classes |
| 3 | `Structural89LowerHalfR7BandThree` | D | 237 | 22/13 | **Partial**: ladder + instance `(41,17) ⇒ 96 ≤ H`; target `2a+b−3` not closed |
| 4 | `Structural90LowerHalfR7BandFive` | D | 1,156 | 33/8 | Band `b ≡ 5 (mod 14)` **CLOSED**: same `2a+b−2 ≤ H`; 5 classes |
| 5 | `A284WidthOneHundredSeventyAndOneHundredSeventyTwo` | A | 896 | 79/23 | `170` obstructed, `172` realized; parity law; 0 `Classical.choice` |
| 6 | `A285WidthOneHundredSeventyFourToEighty` | A | 1,543 | 137/43 | `174/176/178/180` = obstructed/realized/obstructed/realized; 0 `choice` |
| 7 | `Round126RankIndependentMultCapThree` | C | 365 | 27/14 | Low-rank survivors; stale rank-4 conjecture `def` is refuted |
| 8 | `Round126MultCapThreeRefutation` | C | 223 | 11/11 | Rank 4/5/6 kernel counterexamples; all 11 axiom-free |
| 9 | `Round127RankCapFourRefuted` | C | 150 | 8/4 | `¬ RankCapThree r` for `r ≥ 4`; `RankCapThree 3` open |
| 10 | `Round128RankWindowIntervalStructure` | C | 359 | 12/4 | Monotonicity, increments ≤ 1, contiguous level sets, top-peak |
| 11 | `S76GapThreeSpanSixOddCensus` | B | 337 | 10/4 | Span-6 gate table; `4m+16 ≤ P ∨ ResidualGapThree` |
| 12 | `S77LayerTablePeriodLowerBoundAllSpans` | B | 253 | 8/2 | `4m+16 ≤ P` for `span ≠ 6`; real `P=104` witness |
| 13 | `BP134SeventhSuccRankParityBridge` | B′ | 514 | 8/2 | Parity route: `SeventhSuccRankOdd ↔ s₅=e`; **negative** for bypass |
| 14 | `BP134DisplacementFromCensus` | B′ | 307 | 11/2 | Census route: `BottomSheetDisplacement ↔ bottomSheetScalar=0`; **negative** |
| 15 | `BP134BottomSheetDisplacementDirect` | B′ | 646 | 7/2 | **Black-`s₀` branch proved**; white-`s₀` open |
| 16 | `BP135PortVoltageSharpness` | B′ | 316 | 14/1 | Sharpness criterion fully proved; attaining class abstract |
| 17 | `BP136StaircaseLengthArcCount` | B′ | 307 | 8/2 | Census invariant proved; **proved insufficient** to pin `s₅` |
| 18 | `CaseI77SixthFamilyLinearExcess` | D | 1,477 | 30/2 | Resurrected after kernel-memory failure; re-gated `EXIT=0`, `wall=70s` |

`Structural89`'s target is `2a+b−3 ≤ H`, not the band-1/5 form. Bands 1 and 5 share an **identical engine** but have **different residue tables** (7 vs 5); the "one-token copy" hypothesis is **false** `[C §BK; M]`. `CaseI77Sixth`'s earlier quarantine was a stale memory-cap snapshot, not a mathematical rejection `[C §AR]`.

## 4. Front-by-front state

### 4.1 Front A — closed as a research front
`A284` gives the parity classification; `scheme_classification_inhabited` records `M=86` realized / `M=85` obstructed / `M=4` realized / `M=5` obstructed. `A285.tier174_176_178_180_ladder` bundles four new rungs. Further rungs are mechanical; no new mathematics expected `[C §AF; M]`.

### 4.2 Front B — period bound off a single span
`S77` gives `4m+16 ≤ P` for every `span ≠ 6`, with non-vacuity from certified `stdHighwaySE` (`P=104`, `m=2`, `span=10`, `24 ≤ 104`) `[M S77]`. `S76` gives `4m+16 ≤ P ∨ ResidualGapThree` on span 6, so span 6 is the only escape `[M S76]`. This supersedes `BP74`'s weaker `4m+4` / odd-`m` `4m+6` off span 6; on span 6 only the weaker bound remains `[C §V]`.

### 4.3 Front B′
`BP135` proves the arithmetic sharpness criterion (Correction 4). The blocker below is independent of that arithmetic result and is the single blocker for the gap-three/gap-four branch.

### 4.4 Front C — one refuted conjecture, three survivors, one positive theory
Refuted: rank-independent cap 3, and `RankCapThree r` for `r ≥ 4` (Corrections 1–2). Survivors: `RankCapThree 0`; rank-2 dominated class; `N ≤ 12 ⟹ undMult ≤ 3`. Open: `RankCapThree 3` `[C §Z]`.

`Round128` is the positive replacement, headlines unconditional: `rUsedUpTo_mono`; `rUsedUpTo_increment` (`≤ +1`); `undMult_mono` (via `mult_succ`); `rUsedUpTo_interval` (exact-rank level sets are **contiguous intervals**); and `peak_in_window_attained_at_top` (the staircase peak is the window-top value). This explains the census staircase; it asserts no cap `[C §AZ; M]`.

### 4.5 Front D — six bands, not one copy
The odd-`b` ladder splits by `b mod 14 ∈ {1,3,5,9,11,13}`; the `b → b+14` shift is not a free transport, so each band has its own table `[C §§I, K]`.

| band | status | form / evidence |
|:-:|:---|:---|
| `b ≡ 1` | **CLOSED** | `Structural88`, `2a+b−2 ≤ H`; 7 classes; `(37,15) ⇒ 87`, `(65,29) ⇒ 157` |
| `b ≡ 5` | **CLOSED** | `Structural90`, same form; 5 classes; `(45,19) ⇒ 107`, `(73,33) ⇒ 177` |
| `b ≡ 3` | partial | `Structural89`: ladder + `(41,17) ⇒ 96`; `F`/`recurrence`/`closure` missing |
| `b ≡ 9, 11, 13` | in flight / not accepted | no claim in this draft |

The two closed bands use the **same engine** but **different residue tables**; the "identical one-token copy" hypothesis is **false** `[C §BK]`. Band 3's target is `2a+b−3`, so uniformity across all six bands is a conjecture, not a result `[C §BL; M Structural89]`.

## 5. The single blocker — `BottomSheetDisplacement`

Equivalent formulations (proved equivalent where stated):

```
BP130.BottomSheetDisplacement
  = BP133.WhiteS0SeventhSuccIsLowerGate
  = (s₅ = e)
  = BP134P.SeventhSuccRankOdd          -- stableRank(nextPhase⁷ u) % 2 = 1
  = BP134C.bottomSheetScalar = 0       -- x(e) − x(u) = 0
  = (t = 1)                            -- one white E→S phase on B+2
```

- **Black-`s₀` branch: PROVED.** `BP134D.bottomSheet_displacement_of_black_first_step` proves `BP130.BottomSheetDisplacement` in the black-`s₀` case; no named residual hypothesis (`hs5_black` etc.) remains, only the standard black-`s₀` setup hypotheses `[C §AU; M]`.
- **White-`s₀` branch: OPEN, reduced to a lane/visit count.** `t` is the number of white `E→S` phases on `B+2`; target `t = 1`. `BP134C`'s docstring records that confinement + level flow + layer balance force only `t + w ≥ 2` (`w` = white `W→N` phases on `B+2`), not `t = 1` `[M BP134C:42-47]`. That sentence is **prose, not a named Lean theorem** (see §7).

Four attacks are closed as insufficient to prove the **white** branch:

| route | result | reason |
|:---|:---|:---|
| Parity (`BP134P`) | **negative** | return-rank invariants only constrain revisited cells (`v=s₃`, `s₀=s₄`, `u=s₆`); `s₅`'s cell is visited once and its translation class is fresh `[C §AC]` |
| Census / level-flow (`BP134C`) | **negative** | gates confined and `enGate = wsGate`, but this gives only `t+w ≥ 2`; it does not identify the gate `[C §AG]` |
| Counting (`BP136`) | **proved insufficient** | census pins exactly one black `E→N` and one `W→S` gate on `B+2`, but a closed white `S→W→N→E` 4-loop lengthens the staircase and flips `s₅` while both counts stay `1` `[C §BF; M]` |
| Direct geometry (`BP134D`) | **partial** | proves the black-`s₀` branch only; white-`s₀` not covered `[C §AU]` |

The blocker is **not** `ResidualGapThree` itself; it is the remaining lane/visit-count fact inside the span-6 bottom sheet. `BP136.StaircaseSingleRiser` and `s5_black_iff_s5_eq_e` are the current named forms `[M BP136]`.

## 6. Appendix — Daytona RTX 5090 archive (empirical support only, no Lean content)

Sources: the five `>>> STAGE` blocks of `[D] sweep_results.log` and `[D] sat_results.log`. Logs are UTC; archive mtimes `+0800`.

### 6.1 GPU exhaustive two-black-cell pair sweep
`max_steps = 500,000`; lock test `5 × 104 = 520` steps.

| Stage | radius | cells | `states = C(cells,2)` | elapsed (s) | ant steps |
|:-:|---:|---:|---:|---:|---:|
| R=32 | 32 | 4,225 | 8,923,200 | 9.760 | 99,882,778,835 |
| R=50 | 50 | 10,201 | 52,025,100 | 49.781 | 567,451,716,669 |
| R=64 | 64 | 16,641 | 138,453,120 | 126.462 | 1,494,957,211,843 |
| R=80 | 80 | 25,921 | 335,936,160 | 341.330 | 3,604,649,599,526 |
| R=100 | 100 | 40,401 | **816,100,200** | 808.926 | **8,719,929,573,884** |
| Σ effort (not a state count) | — | — | 1,351,437,780 | 1,336.259 | 14,486,870,880,757 |

Certified configuration count is the **largest stage**, `816,100,200 = C(40401,2)`. Never quote `1,351,437,780` as a state count: stages are nested, so it is a sum over stages; `14.49 × 10¹²` steps is an effort figure. Payload: **100.000000 %** `standard 104-highway` at every stage; 20/20 zero counters; `(−2,−2)` drift share 65.87 % → 95.99 %; max entry delay `T_entry = 248,607` `[D]`.

SAT side (box `z ∈ [−10,10]`, `u ∈ [−20,12]`, drift `(−2,−2)`, `--free-start --plain`): **6 × `s UNSATISFIABLE`** (`P = 50, 62, 64, 70, 74, 80`; 85,819 s total), **0 × `s SATISFIABLE`**, **1 × `s UNKNOWN`** (`p104_parafrost_gpu`, 85,619 s), **8 jobs with no verdict**. `s UNSATISFIABLE` is box-relative: no such period-`P` word in this box, not "no highway of period `P` exists." These are `\SAT`-grade rows; no LRAT/LPR object retained `[D]`.

### 6.2 The four material corrections to `SUMMARY.md` — quoted as corrections
- **C-1 (D-1) — GPU time is 22.27 min, not 15 min.** `9.760 + 49.781 + 126.462 + 341.330 + 808.926 = 1,336.259 s = 22.27 min`; wall clock `15:20:09 → 15:43:11 = 23 min 02 s`. "15 min" understates GPU cost by about 48 %.
- **C-2 (D-2) — mtime range is `23:23:44 … 23:45:46 +0800`, not `23:44:36 … 23:45:46`.** Of 42 files, **25** are in the earlier batch `23:23:44–23:24:51` and **17** in `23:44:36–23:45:46`; the quoted interval excludes 60 % of the archive.
- **C-3 (D-3) — newest artifact is `P74_kissat.out`, not `P100_parafrost.out`.** `P74_kissat.out` mtime `15:45:41.895Z` is **4.11 s** before the `15:45:46.591Z` stamp; `P100_parafrost.out` `15:45:12.870Z` is **33.13 s** before and is neither newest nor 5 s from the stamp.
- **C-4 (D-4) — §3B agreement is `+8.9 … +28.7 s`, and all mtimes are copy times.** Deltas: `P84 +10.50`, `P88 +11.64`, `P92 +8.88`, `P96(CPU) +17.31`, `p104_cpu +10.48`, `P100(CPU) +28.73` s. `P80_kissat.out`'s `DONE` is `12:05:05Z` but mtime `15:23:48Z` (3 h 18 m gap); all 42 mtimes form an alphabetical 2–4 s-spaced copy sequence. §3B's *conclusion* (six jobs ran ~85 k s, killed mid-search, no verdict) still holds on Kissat internal clocks and missing `s` lines.

Minor corrections carried: `gen_*.log` sizes 48–50 B (not 48–51); top-50 coordinate bound `|coord| ≤ 70` (not 62; witness `(−28,70)` at rank 50, though all extremal `T_entry` values appear already at `R=64`); quoted `sha1` digests not reproducible as stated, though `R=80 ≡ R=100` byte-equality is confirmed; histogram tails 11.24/4.88/3.03/1.96/1.26 % and 94.22–99.29 % (not "< 1.3 %"/"96.7–99.7 %") `[D]`.

**Headline integrity.** All 21 headline numbers in `SUMMARY.md` re-derive exactly (5 stage `states`, 5 `elapsed`, Σ, both `×10¹²` step figures, `816,100,200 = C(40401,2)`, `6 / 0 / 1` tallies, `15:45:46Z` stamp ≡ mtime `23:45:46 +0800`). The archive proves no theorem, refutes no Lean claim, touches no kernel statement `[D]`.

## 7. Verification ledger, unverified items, and contradictions

### 7.1 Checked read-only for this draft
Read `audit_v23_report.json`, `AUDIT_V23_REPORT.md`, `RECONCILIATION.md`; §1 figures reproduce from the JSON (`summary`, `checks`, `declaration_extraction`) `[A]`. Read `CAMPAIGN_STATE.md` sections F–BO for gate results/statuses `[C]`. Read theorem statements and headers of the 18 post-v2.3 modules; measured all 18 with `wc -l` `[M]`. Re-read the five Daytona stage blocks and C-1…C-4 arithmetic `[D]`. No Lean, `lake`, or `pdflatex` was run; no theorem was re-proved by me.

### 7.2 UNVERIFIED (do not quote as an independent audit)
- **Post-v2.3 `prints/free` counts** in §3 are Lead gate records `[C; G]`, not audit recomputation. I did not run `#print axioms`; the canonical JSON covers only the 317.
- `A284`/`A285` **0 `Classical.choice`** is a Lead grep on gate logs `[C §§T, AF]`, not a JSON field.
- `BP134C`'s `t + w ≥ 2` is **prose** in the file header; no named theorem asserts it. The `t = 1` target is a prose arithmetic form, not a Lean definition `[M BP134C:42-47]`.
- `BP136`'s "staircase lengthening" argument is prose; Lean content is the gate count and equivalences, not a theorem quantifying over inserted 4-loops `[M BP136]`.
- Daytona `P = 80`/`84`/`104` CNF sizes are `unverified` in the archive itself (missing `gen_80.log`, `gen_84.log`, no `gen_104`); the 998-clause header/parser gap at `P = 100` is unresolved `[D]`.
- Per-module content of `Round123` (rank-24 / `|L′| = 5` deficits) is not audited here; it is inside the canonical 317 but not part of the delta claims.

### 7.3 Contradictions found while drafting
1. **Old draft §1 vs Audit v2.3.** Old draft says "No v2.3 aggregate exists yet" and carries `<<AUDIT_V23_PLACEHOLDER>>`; JSON says `verdict=PASS`, `317/208,910/8,570/1,946`. Stale, not wrong at its timestamp.
2. **Old draft A282/A283 rows vs A284.** Old rows say "ladder closed 142→166 / 142→168"; the parity law obstructs `n ≡ 2 (mod 4)`, so `n=166` (`M=83`) is obstructed while `n=168` (`M=84`) is realized. The old phrase conflates "addressed" with "realized." Correct: classified 142–180, realized at `n ≡ 0 (mod 4)`.
3. **Old draft §3 item 4 vs its own 18:05 correction.** The table row still says "sharp constant is 3," while the appended correction says the cap-3 conjecture is refuted. The correction is right; `Round126R` settles it.
4. **Old draft §5 Front A vs A284/A285.** Old blocker table says Front A needs "only the next mechanical rung"; A284 proves a general parity law and A285 closes the range, so Front A is closed as a research front.
5. **Old draft §3 item 5 vs BP134D.** Old draft says `BottomSheetDisplacement` is "stated as a `def`, not a theorem"; `BP134D` now proves the black-`s₀` branch. The white branch remains open.
6. **`Round126RankIndependentMultCapThree` internal label.** `rankFourUndirectedCapThreeConjecture` is labelled OPEN, but `Round126R`/`Round127` prove `RankCapThree 4` false. The label is stale; the `def` is not a theorem.
7. **Module-count wording in the brief.** It says "17 modules" but lists 18, and `CAMPAIGN_STATE.md §BO` records 18. This draft lists all 18 and marks them outside the canonical 317.

No numerical contradiction was found inside the v2.3 JSON, `AUDIT_V23_REPORT.md`, or `RECONCILIATION.md`; their four headline numbers and `291 → 317` deltas agree.

*End of draft. Nothing here is published. Canonical quotable aggregate: Audit v2.3 — 317 modules / 208,910 lines / 8,570 theorems / 1,946 axiom-free — with §3 kept strictly outside it.*
