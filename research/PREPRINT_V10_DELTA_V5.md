# Preprint v10 — delta v5 (against canonical Audit **v2.4**)

**Status: DRAFT. Nothing is published.** No preprint has been posted, no tag cut, no release made, no Zenodo deposit, no PDF built. This file is the paper-ready statement of everything established **since v2.3**, written against the canonical aggregate **v2.4 = `343` modules / `224,231` lines / `9,121` theorems / `2,060` axiom-free**, which **remains canonical** and is unchanged by round 21 `[C §EA]`.

**Supersession.** This file **supersedes** `research/PREPRINT_V10_DELTA_V4.md` (and, transitively, `V3`, `V2` and `DRAFT`). Exactly three V4 statements are corrected here, and each is named where it occurs, not only here:

1. **V4 §5.5's standing caveat** — "no certified word realising the even/`c+N`-even off-midpoint class is known" — **is now FALSE**. It was true when `B140` wrote it (mtime-stamped prose at `[M B140:85-93]`) and was falsified by `BP141.w208` in round 21 (§5.6 here).
2. **V4 §8.2's family-14 accounting** is **incomplete, not wrong on the number**: it reported the count `14 = 13 standard + 1 resource-classed` correctly, but did not know that the repository contains **two different objects both labelled "the 14th Case I family"**. The count stands; the *identity* of family 14 is now stated explicitly (§9 here, which is the section a reader must not skip).
3. **V4 §8.2's paragraph on `CaseI81Fam14PotentialClosure`** described it as a "declared partial" of *family 14*. It is a declared partial of a **different family** — the candidate **15th** — and the `CaseI82Fam14EastBandClosure` progress (13 of 54 classes) belongs to that 15th family, not to family 14 (§8.3, §9).

Everything else in V4 is carried forward unchanged in substance, condensed in form.

**Write discipline.** Only this file was written. No `.lean` file was edited; `lean`, `lake build` and `pdflatex` were not run; no quarantine item was moved; `CAMPAIGN_STATE.md`, the gate logs and the audit JSON were read only. Every figure below is either (a) re-derived from a file I opened, (b) quoted from a **gate-log** record, or (c) marked **UNVERIFIED**.

## Source key and citation convention

`[C §XX]` = `research/CAMPAIGN_STATE.md`, cited by **section marker only** (never by line number — that file is append-only and moves several hundred lines per round). `[M <Name>]` = the named `.lean` module (read-only); line references are to that module. `[G21]` = `research/gate-logs-2026-12-09-round21/*.log` (`*.lead.log` = the Lead's `-M1536 -DwarningAsError=true` re-gate; `*.olean.log` = the `-o` re-run). `[G]` = `research/gate-logs-2026-12-09-round19|round20`. `[A24]` = `scratch-codex/audit-v24/`; `[A25]` = `scratch-codex/audit-v25/`. `[D]` = `research/daytona-2026-12-08/{sweep_results.log, sat_results.log, SUMMARY.md, DAYTONA_CROSSCHECK_ROUND21.md}`. `[W]` = `scratch-codex/persist-bprime/bp141_slack_census_wide.py`. `[Q2]` = `quarantine-2026-12-09/CaseI82_83_FAM14_QUARANTINE_REASON.txt`. Line counts are my own `wc -l`.

Two scope words are used strictly throughout: **finite-window** = a `∀`-with-numeric-bounds fact over one named board and a bounded `N`; **abstract tier** = a statement over the port-system model, not over `Nat → Bool` words. A third is added in v5: **word tier** = a statement with an explicit `ConsistentWord P w` hypothesis or an explicit `∃ w : Nat → Bool`.

---

## 0. Abstract — what this delta establishes

Twelve statements, in one place, each with the qualifier that makes it true:

1. **`RankCapThree 3` is false**, kernel-checked and axiom-free; anti-monotonicity kills every `r ≥ 3`; `RankCapThree 0` is true; ranks 1 and 2 are **finite census only** (§2).
2. The **exact maximal rank intervals** of `tbBoard` on `N ∈ [8,40]` — a **finite-window** census — and, new in v5, the **exact cap-3 window `[8,22]`** with both boundary certificates and the **two-sided** separation of rank from multiplicity (`Round132`, §3.2).
3. `4m + 12 ≤ P` (all `m`) and `4m + 14 ≤ P` (odd `m`) are **all-span** (`S80`) and, new in v5, **all-word** read through the layer table (`S81`), together with the layer-count window `5 ≤ L` and `2L + 2m ≤ P + 2` (§4).
4. **Front B′ has lost half its open point.** The even / `c+N`-even / off-midpoint class is **REALISED at the `Nat → Bool` tier** with `slack = 2` exactly, by the 208-step word `w208` (`k = 6`, `m = 4`, `N = 50`, `c = 8`, `v_N = 6 = c−2`) (§5.6). This **retracts `B140`'s "no certified word … is known" sentence**.
5. The **midpoint half remains OPEN**: no word with `v_N = c = k + m/2` is known, both standard instances are *proved not to be* midpoint words, and the question is carried as a bare `Prop` whose only proof of "realised or refuted" is `Classical.em` (§5.6).
6. A single **word-level slack master** for both parities, with the **exact two-point attaining sets** as set equalities, plus `b141_word_gap` naming the abstract-vs-word gap as a `Prop` (`B141`, §5.5).
7. The negative that **no finite sharp upper bound exists** remains confined to the **abstract tier** (§5.3), and **Front B and Front B′ are the same question at `m = 2`** (§6).
9. Front A: `n = 188`/`192` realised, `n = 190` a genuine `¬∃`-over-all-blocks obstruction; and new in v5, **`n = 8` is realised, not obstructed**, while the `n = 10` shape lemma is strengthened from 6 to **16 conjuncts per `j`** (`A288`, §7).
10. Front D: the `r = 7` lower-half classification bundled 7/7; the **`r = 9` upper half** classified into 4 bands with band 6 empty; and Case I families **14 proved = 13 standard + 1 resource-classed** — with **family 14 now unambiguously identified** and the q=5 object demoted to a **candidate 15th family at 13 of 54 classes** (§8, §9).
11. A **broad census** (2,780,160 systems, `m ≤ 1024`) with **0 counterexamples** to `2 ≤ slack` off the midpoint, which also *completes* rather than merely widens `BP140`'s word-admissible domain (§11). And two **process findings**: the `sorry`-smuggling incident of round 19, and a round-21 quarantine whose two files emitted **0 `#print axioms`** and were therefore never machine-verifiable — plus the observation that both names reappeared in the frontier afterwards (§10).

**v2.4 supersedes v2.3** (§1). **Nothing is published** (§14).

---

## 1. The canonical aggregate, and what "supersedes" means here

**v2.4 is the only quotable aggregate. v2.3 is superseded** and may be cited only when explicitly labelled as history. Round 21 did **not** change it: the seven round-21 modules are all *outside* the v2.4 snapshot `[C §EA]`.

| metric | v2.4 | v2.3 (frozen baseline) | delta |
| :--- | ---: | ---: | ---: |
| modules | **343** | 317 | **+26** |
| lines | **224,231** | 208,910 | **+15,321** |
| theorems swept | **9,121 / 9,121** (100.0 %) | 8,570 | **+551** |
| completely axiom-free | **2,060** | 1,946 | **+114** |
| forbidden axioms / backdoor code hits / freshness gaps / namespace mismatches | **0 / 0 / 0 / 0** | 0 / 0 / 0 / 0 | 0 |

Lead re-ran the audit independently on current bytes: `verdict=PASS`, `exit=0`, `wall=223.2 s`, reproducing the delegate run exactly `[C §DM; A24]`. Allowed axiom set is exactly `{Classical.choice, Quot.sound, propext}`; no `sorryAx`, no `Lean.ofReduceBool` `[A24].checks.check2_axiom_sweep`. Redeclarations **13 total, 0 new**; name regression **PASS** (`8,557 → 9,108` unique names, `only_in_v23 = 0`) `[A24.declaration_extraction]`.

**Round 21 was gated 7/7, all by the Lead, all re-run with `-o`** so the frontier contains checked `.olean`s: across the seven, **0 errors, 0 warnings, `sorryAx` = 0, `Lean.ofReduceBool` = 0, custom `axiom` = 0, `native_decide` = 0, `unsafe` = 0, `implemented_by` = 0**, with axiom sets only `{propext}`, `{propext, Quot.sound}`, `{propext, Classical.choice, Quot.sound}`, `none` `[C §DW; G21]`. **None of the seven is inside 343 / 224,231 / 9,121 / 2,060** — their lines and theorems must not be added to any v2.4 total.

**Outside every total:** the quarantine memory failures (`CaseI76FifthFamilyLinearExcess`, `CaseI77FifthFamilyLinearExcessV2`, `CaseI79FourteenthFamilyLinearExcess`, `CaseI80FourteenthFamilyLinearExcessV2`), the `BP137` `sorry` draft, `CaseI80Fam14Prefix`/`CaseI80Fam14Cases` (post-snapshot), and — added in round 21 — `CaseI82Fam14ClosureCaseSplit`/`CaseI83Fam14StepClosures` `[C §DL, §DQ; G21]`.

**A note on print counts.** The `prints` column of the round-21 gate table in `[C §DW]` counts textual occurrences of `#print axioms`; the gate logs `[G21]` count *emitted* axiom lines. The two differ by exactly the docstring sentence "`#print axioms` for every public theorem is printed at the bottom", which several headers contain (`BP141` 10 emitted vs 11 listed; `B141` 13 vs 14; `Round132` 24 vs 25 source occurrences, one of them a prose mention at `[M Round132:37]`). This file quotes **emitted** counts.

---

## 2. `RankCapThree 3` is **FALSE** — and the whole rung ladder from 3 up

`Round130RankThreeRefuted` (**200 lines**, 12 declarations, **9 axiom-free**) proves, by plain kernel `decide` (no `native_decide`, no compiler-side reduction leaf):

- `rankCapThree_three_false : ¬ LangtonsAnt.Round126.RankCapThree 3`;
- `rankCapThree_three_false'` — the same as an explicit existential refutation;
- `rankCapThree_false_of_ge_three : 3 ≤ r → ¬ RankCapThree r` — **anti-monotonicity in `r` kills every rung from 3 up**, superseding delta-v2's weaker "false for every `r ≥ 4`";
- `rankCapThree_zero : RankCapThree 0` — **TRUE** (tree regime, `undMult ≤ 1`);
- `round130_rank_cap_ledger` — the four-part bundle `[M Round130:121,133,147,167,188]`.

The headline axiom line reads `'LangtonsAnt.Round130.rankCapThree_three_false' does not depend on any axioms` `[G; C §CO]`.

**The witness, exactly.** `cex3` = black cells `{(0,1), (1,0), (3,0), (3,1)}`, ant at `(0,0)` facing north. Horizon `N = 22`; pair `{(1,0),(1,1)}`. Then `rUsedUpTo cex3 22 = 3` and `undMult cex3 22 (1,0) (1,1) = 4`, and the traversal is directed `4` forward / `0` reverse. The 8-tuple is `V = 14, E = 16, rank = 3, revisit = 6, land = 13, qUsed = 3` `[M Round130:75,81,88,96,106]`. Asserting `rUsedUpTo cex3 22 = 4` on the same board **fails** `decide` `[C §CO]`. It came from an independent Python census (`persist-c/rank3_mult_census.py`, 147 s, **3,578,846 boards** / **57,734,467** `(board,N)` horizons, 0 unclosed branches) that found exactly **3** violating boards at `|B| = 4`, all the same 4-cell shape in three orientations, with all 15 proper subsets peaking at rank-3 `undMult ≤ 3`; `Round130`'s own docstring says *"This file discovered nothing"* `[M Round130:1-15; C §CJ]`.

**The cap ledger, with the trust anchor of each rung `[C §CK, §CP]`:**

| rung | status | anchor |
| :--- | :--- | :--- |
| `r = 0` | **TRUE** (`undMult ≤ 1`) | kernel (`rankCapThree_zero`) |
| `r = 1` / `r = 2` | `r = 1`: **neither proved nor refuted — finite census only**. `r = 2`: true **only in the dominated class** `revisitCount ≤ rUsedUpTo`, **not in general** | 3.58 M-board census (cannot prove a `∀`) / kernel with a restricted hypothesis |
| `r = 3` | **FALSE** | kernel, axiom-free |
| `r ≥ 3` | **FALSE** | `rankCapThree_false_of_ge_three` |

**Statement discipline.** `RankCapThree 1` and `RankCapThree 2` are **not theorems** and must not be printed as results. `Round129`'s unconditional gate proves `∀ N, 15 ≤ N → N ≤ 22 → ∀ u v, undMult tbBoard N u v ≤ 3`, and its docstring states verbatim that it *"is **not** the universal statement `RankCapThree 3`, and it is **not** a general claim over all boards"* `[M Round129:36-38,219,248,261]`. `Round126RankIndependentMultCapThree` still carries `def rankFourUndirectedCapThreeConjecture : Prop := RankCapThree 4` labelled "CONJECTURE (OPEN)"; it is a refuted proposition *definition* and must never be cited as open.

---

## 3. Front C — the exact maximal rank intervals, and the exact cap-3 window

### 3.1 The interval table (finite window)

`Round131RankWindowIntervalStructure` (**388 lines**, 21 prints, **9 axiom-free**, 0 errors) proves the exact maximal rank intervals of `tbBoard` on **`N ∈ [8, 40]`** `[M Round131:125,132,140,147,156,186; C round-20 §Round131]`:

rank 1 → `[8, 12]`; rank 2 → `[13, 14]`; rank 3 → `[15, 22]`; rank 4 → `[23, 27]`; rank 5 → `[28, 29]`.

Rank **6** starts at `N = 30` and rank **7** at `N = 38`; both lie outside the `k = 1..5` range asked for by the module and are recorded **only as boundary facts** `[M Round131 header]`. The proof is structural (`r131_rUsedUpTo_monotone` inherited from `Round128`'s `rUsedUpTo_mono_of_le`) plus one axiom-free `decide` leaf per boundary and a second for adjacency `[M Round131:108,166,177,235,263]`.

**Scope qualifier, binding.** These are **finite-window** statements on the single board `twoBlack`. A finite-window interval table is not a cap theorem at any rank.

### 3.2 **NEW (round 21)** — `Round132RankWindowThreeGate`: the exact cap-3 window `[8, 22]`

`Round132RankWindowThreeGate` (**290 lines**, **24 emitted `#print axioms`**, **14 axiom-free**, `EXIT=0`, 3 s, 0 warnings, 73,640 B `.olean`; axiom sets `[propext, Classical.choice, Quot.sound]` ×6, `[propext, Quot.sound]` ×2, axiom-free ×14) `[M Round132; G21; C §DR]`.

| fact | statement | axioms |
| :--- | :--- | :--- |
| `round132_three_window` | `∀ N, 8 ≤ N → N ≤ 22 → rUsedUpTo tbBoard N ≤ 3` | `[propext, Quot.sound]` |
| `round132_three_window_upper_boundary` | `rUsedUpTo tbBoard 23 = 4` | **none** |
| `round132_three_window_upper_boundary_fails` | `¬ (rUsedUpTo tbBoard 23 ≤ 3)` | **none** |
| `round132_three_window_lower_boundary` | `rUsedUpTo tbBoard 7 = 0 ∧ rUsedUpTo tbBoard 8 = 1` | **none** |
| `round132_three_window_top_saturated` | `rUsedUpTo tbBoard 22 = 3` (the bound is attained, not vacuous) | **none** |
| `round132_window_finite` | `∃ N, 22 < N ∧ ¬ (rUsedUpTo tbBoard N ≤ 3)` | **none** |
| `round132_rank_three_vs_mult` / `round132_master` | both non-implications as a pair; resp. the 8-conjunct bundle of all of the above | `[propext, Classical.choice, Quot.sound]` |

**Why this is a gate and not a `decide` wall:** the window is proved **structurally** — `rUsedUpTo_mono_of_le` bounds the rank by its value at `N = 22`, which is one kernel `decide` leaf equal to `3` — while the boundary claims are four separate closed-numeral `decide`s. The `= 4` at `N = 23` is a certificate, and the failure of the `≤ 3` conclusion at that horizon is *derived* from it (`Nat.not_succ_le_self`), never re-decided `[M Round132:98,110,225,232,252]`.

**The rank-vs-multiplicity separation, both directions** (this is the part the earlier deltas did not have):

**Direction A** (`round132_rank_le_three_not_impl_mult_le_three`): `rUsedUpTo ≤ 3` does **not** force `undMult ≤ 3` — witness `cex3` at `N = 22` (rank `3`, multiplicity `4`). **Direction B** (`round132_undMult_le_three_not_impl_rank_le_three`): `undMult ≤ 3` does **not** force `rUsedUpTo ≤ 3` — witness `tbBoard` at `N = 23`, where *every* undirected edge has multiplicity `≤ 3` (via `Round129.undMult_le_maxUndMult` and the decided peak `= 3`) yet the rank is `4`.

So the two predicates are **logically independent** on the window and at its closing boundary. Before round 21 the archive had one direction only.

**`round132_window_not_universal` is a bare `Prop`** — `def round132_window_not_universal : Prop := ∀ s N u v, rUsedUpTo s N ≤ 3 → undMult s N u v ≤ 3` — a named marker of what the finite window must not be conflated with. It is **not** a theorem, **not** a `sorry`, and it is in fact **false** (Direction A re-derives its negation). It is *not* a restatement of `RankCapThree 3 = FALSE`; the two refutations are of different statements `[M Round132:258-262; C §DR]`.

**Front C status: COMPLETE** — interval table, cap-3 window, boundary certificates, independence both ways, finiteness, with the universal claim named and not asserted `[C §EA]`.

---

## 4. Front B — the layer-table constants: `S80` all-span, `S81` all-word

### 4.1 `S80` (carried from v4) — the constants are **ALL-SPAN**, not span-6

`S80LayerTableSpanSixSharpConstants` (**278 lines**, 10 prints, **3 axiom-free**) proves, with only `0 < m`, `ConsistentWord P w`, `wordDrift P w = diagDrift m` and **no span hypothesis at all** `[M S80:84,92,159,186]`:

`s80_span_six_sharp_all` gives `4*m + 12 ≤ P`; `s80_span_six_sharp_odd` gives `m % 2 = 1 → 4*m + 14 ≤ P`; `s80_sixteen_iff_growth_non_tight` is the **equivalence** `ResidualGapThree → (4*m + 16 ≤ P ↔ 2*m + 4 ≤ wordGrowth P w)`, not a flat bound; `s80_span_six_sharp_master` bundles them.

**The `span_six` in those names understates them, and the paper must not inherit the name** `[M S80:33-40; C round-20 §S80]`. `s80_tight_models_attain` is **arithmetic-only** — `decide` on closed numerals, no `Nat → Bool` word — so it says only that the constants cannot be raised *by the arithmetic route alone* `[M S80:143 and the honesty ledger at :38-44]`.

### 4.2 **NEW (round 21)** — `S81LayerTablePeriodLowerBound`: the same constants, **all-word**, via the period route

`S81LayerTablePeriodLowerBound` (**307 lines**, **10 emitted prints**, **1 axiom-free**, `EXIT=0`, 3 s, 123,432 B `.olean`) re-derives the sharp constant **as an all-word period bound** and adds the **layer-count window** that ties the period to the number of occupied layers `[M S81; G21; C §DW]`.

| theorem | statement | scope | axioms |
| :--- | :--- | :--- | :--- |
| `s81_layer_period_lower_bound` | `4*m + 12 ≤ P` | **∀ `m`, ∀ `P`, ∀ `w : Nat → Bool`** | `[propext, Classical.choice, Quot.sound]` |
| `s81_layer_period_lower_bound_odd` | `m % 2 = 1 → 4*m + 14 ≤ P` | same, all-word | same |
| `s81_layer_window_structure` | `5 ≤ numLayers P w ∧ 2*numLayers P w + 2*m ≤ P + 2` | same, all-word | same |
| `s81_period_implies_five_layers` / `s81_layer_period_master` | under `4*m + 12 ≤ P`: `5 ≤ numLayers P w`; resp. the bundle of the two headline conjuncts | same, all-word | same |
| `s81_arithmetic_witnesses` | closed numerals only, **no word** | arithmetic-only | **none** |

Here `numLayers P w := topLayer P w − botLayer P w + 1`, so the second bound is the layer-count form of `span ≤ 2*N` together with `P = 4*N + 2*m`: since `span = L − 1` and `span ≤ 2N`, `2(L−1) ≤ 4N = P − 2m`, i.e. **`2L + 2m ≤ P + 2`**, equivalently `L ≤ (P − 2m)/2 + 1` `[M S81:105,158]`.

**Relation to §4.1, stated exactly.** `S81`'s `4m+12` (all `m`) and `4m+14` (odd `m`) are **the same constant family as `S80`**, and both trace to the same unconditional gap-three package `S65.gap_three_unconditional`; `S81` obtains them through the **period route** and adds the layer-count coordinate, which `S80` does not state. The correct reading of the `S76`/`S77`/`S80`/`S81` quartet is therefore: a **span-independent floor with a two-step parity gap**, plus one span (`6`) where a stronger bound is unavailable without the residual, plus a two-sided **layer-count window** `[M S77:110,143,161; M S76:262,279; M S81:1-30]`.

**Honesty ledger for `S81` — three things it says it does not prove** `[M S81:26-44]`:

- **Attainment** of `P = 4m + 12` by a real word — **OPEN**.
- The span-6 `ResidualGapThree` **existence** question — **OPEN**, and this is the campaign's standing open input (§6).
- Any flat `4*m + 16 ≤ P` bound — **not proved**.

`s81_arithmetic_witnesses` is a `decide` on closed numerals (`4·2+12 = 20 ≤ 104`, `4·3+14 = 26`, `L = 11`, `2·11+2·2 = 26 ≤ 106`) and is explicitly **not** a sharpness or attainment theorem.

**Non-vacuity: two in-file `Nat → Bool` witnesses.** `s81_highwaySE` (the standard 104-step word rotated to phase 7) and `s81_highwaySE_phase9` (phase 9) are both certified consistent with drift `(2,−2)`, and both instantiate the all-word theorems at `m = 2, P = 104` (`s81_highwaySE_layer_period_witness`, `s81_highwaySE_phase9_layer_period_witness`); the concrete layer count is `numLayers 104 s81_highwaySE = 11` `[M S81:236,251,269,280]`.

**One naming defect, recorded as such.** The header's phrase "no re-use of the campaign word *constant*" overstates the separation: the module itself proves `s81_highwaySE_eq_std : s81_highwaySE = TwoCellDiagonal.stdHighwaySE` **by `rfl`** `[M S81:208]`. So witness 1 *is* the campaign word, definitionally; only witness 2 (phase 9) is a genuinely different `Nat → Bool` function. The mathematical content is unaffected — the all-word theorems hold for every word, and the two instantiations are legitimate — but a reader should not be told there are two independent words when there is one and one rotation. This is the same defect class as `BP137.residueSharpBound`, `S80`'s span-6 naming, `Structural84`'s "witnesses" and `CaseI83`'s `closed_classes` (§9, §10).

---

## 5. Front B′ — the voltage chain, now with half its open point closed

All modules work at the same object: for a consistent diagonal word, `v_N := turnVoltage P w .north`, `k := windingNumber P w`, `N := northCount P w`, and `slack := tailVoltageSlack m P w := tailVoltageMax − max(v_N, v_E)`. The midpoints are `k + ⌊m/2⌋` and `k + ⌈m/2⌉`; for even `m` they coincide at `c := k + m/2`.

### 5.1 `BP135` (316 lines) — the tight criterion; `BP137` — class minimum under a misleading name

Under `ConsistentWord` and `wordDrift = diagDrift m`, `BP135` proves `slack = 0 ↔ v_N ∈ {k + ⌊m/2⌋, k + ⌈m/2⌉}` in **both** directions, plus `slack_ge_one_off_midpoint` and `strictness_dichotomy` `[M BP135:150,180,192,200,211,230]`. The attaining class is inhabited **only by an abstract port system** (`witness_slack_zero_abstract`: `k = 2`, `m = 2`, `N = 5`, `P = 24`, loads `(5,7,7,5)`, `v = (3,3,1,1)`) `[M BP135:289]`. The only certified `Nat → Bool` consistent diagonal word then known — the standard 104-step highway — has `v_N = 3`, both midpoints `4`, hence `slack = 1` `[M BP135:259,264]` — **v5 note:** a second, 208-step word now certifies the off-midpoint class (§5.6). `BP137PortVoltageGeneralResidues` (431 lines, 24/25 prints, 5 axiom-free) defines `residueSharpBound k m x = baseBound k m + (0|1)` with `baseBound k m = k + ⌈m/2⌉`, proves `baseBound_le_tailVoltageMax` and the class dichotomy, bundled in `bp137_master`; `BP137LaneMultiplicity` (**642 lines**, 7 prints, 2 axiom-free, `EXIT=0`, 5 s) supplies lane distinctness `s0/s2/s6` at `m ≥ 2/3` and `s0_white_excursion_s5white_contra` `[M BP137; G; C §CA, round-19]`.

**Name defect, corrected in reading, not in code.** `residueSharpBound` is `baseBound + (0|1)` *by definition*, so its `_iff` lemmas are definitional bookkeeping, not tightness claims about `tailVoltageMax`. Read the name as **`residueMinimumBound`** `[C round-20]`.

### 5.2 `BP139` (343 lines) and `BP140` (236 lines) — the even-`m` laws

`BP139`, under only `ConsistentWord`, `wordDrift = diagDrift m`, `m % 2 = 0`, gives `north_turnVoltage_parity` (`∃ u, v_N = N + 2u`), the **completion law `even_slack_eq : slack = |v_N − c|`**, the residue dichotomy `even_slack_ge_one_of_odd_residue` / `even_slack_ne_one_of_even_residue`, `even_slack_ge_two_off_midpoint_of_even_residue`, `even_master`, and the concrete `standard_residue_odd` (`c + N = 29`, odd, `slack = 1`). All its `#print axioms` lines carry `[propext, Quot.sound]` (+ `Classical.choice`), **0 `sorryAx`**. The strengthening that upgrades rather than reduces: on the `c+N`-even, off-midpoint subclass the constant is `base + 2` `[M BP139:106,135,161,191,218,266,287,310,323; C §CS]`.

`BP140` reduces the four-tuple table `v = (k+m/2, k+m/2, k−m/2, k−m/2)` to the **single scalar** `v_N = k + m/2` (`midpoint_table_iff_vN`), adds the census identity `total_counts_int` (`totalRight = 2N + 2k + m`, `totalLeft = 2N + m − 2k`), and proves `word_level_strictness_of_midpoint_impossible`: for even `m`, `v_N ≠ k + m/2 ⟹ k + m/2 + 1 ≤ tailVoltageMax` **unconditionally** `[M BP140:102,126,142,169,190]`.

**The period-bound lever is a negative, and it is decisive.** `s77_period_bound_insufficient : 4*m + 16 ≤ P = 4*N + 2*m` is *exactly* `m/2 + 4 ≤ N`, which every midpoint-table candidate with large enough `N` satisfies; and `abstract_witness_satisfies_period_bound` shows the `(k=2, m=2, N=5)` abstract system attains it with **equality** (`24 = 24`) `[M BP140:208,219; C §DC]`. The table survives every currently-proved invariant; ruling it out needs a genuinely new **word-level** (rank/layer) invariant `[M BP140:47-56]`.

### 5.3 `B140` (825 lines, 45 prints, **22 axiom-free**) — the odd half, the exact two-point sets, the unboundedness negative

**The odd-`m` half is closed at word level.** With `a = k + ⌊m/2⌋`, `b = k + ⌈m/2⌉ = a + 1`: `odd_residue_dichotomy` gives all four (side × residue) cases plus `odd_off_midpoint_below_or_above`; `odd_slack_ge_two_of_off_midpoint` records `2 ≤ slack`; the attaining set is pinned **exactly** by `odd_slack_two_iff : slack = 2 ↔ (v_N = a−2 ∧ a+N even) ∨ (v_N = b+2 ∧ b+N even)`.
**The even-`m` reframing:** `even_slack_two_iff_distance_two` turns `BP139.even_slack_eq` into the **set equality** `{v_N : slack = 2} = {c−2} ∪ {c+2}`; `even_off_midpoint_slack_min_two` states the class minimum `2` together with that set.
**`b140_even_offmid_unbounded` — no finite sharp bound exists:** `∀ n, ∃ s : PortSystem, psValid s ∧ psEvenM s ∧ psBPlusNEven s ∧ psOffMidpoint s ∧ n ≤ psSlack s`, via `slackFamily n` with `psSlack (slackFamily n) = 2n`; alongside it `b140_even_offmid_sharp` shows `3 ≤ slack` is false on the class, and `b140_even_offmid_slack_ge_three_attained` shows the class is not confined to `2` `[M B140:295,334,381,393,647,661,680,689,700,750]`.

**Tier qualifier, mandatory.** The `PortSystem`-quantified items are **abstract-tier**: they concern the port-system model, **not** `Nat → Bool` words.

**★ V4 §5.5's caveat sentence is now FALSE and is retracted here.** `B140`'s "Honest note" says, verbatim:

> *"No certified word realising the even/`c+N`-even off-midpoint class is known; the port-system certificates show the constant `2` is the class minimum and that the slack is unbounded above."* `[M B140:85-93, sentence at :90-92]`

That sentence **was true at B140** (mtime-stamped: the file predates round 21) and is **false now**. It must be quoted only in the past tense — *"was not known at `B140`; realised by `BP141.w208`"* — or not at all. §5.6 states the replacement.

**Net effect on the paper's vocabulary.** Across `BP135`/`BP137`/`BP139`/`BP140`/`B140` the word **"sharp" cannot mean a uniform upper bound** anywhere. The correct triple is: **minimum** over the class = `2`; **exact attaining sets** `{c−2} ∪ {c+2}` (even `m`) and the two-point odd-`m` set; **slack unbounded above** in the abstract model.

### 5.4 Module ledger for the voltage chain (both rounds)

| module | lines | emitted prints / axiom-free | contributes | tier of its headline |
| :--- | ---: | :--- | :--- | :--- |
| `BP135` + `BP137` (×2) | 316 + 431 + 642 | 15 / —, 24 / 5, 7 / 2 | `slack = 0 ↔ v_N` is a midpoint; `baseBound ≤ tailVoltageMax`; lane distinctness | word-level (attainment witness **abstract**) |
| `BP139WordLevelStrictness` | 343 | 10 / 0 | even-`m` completion law `slack = \|v_N − c\|`, residue dichotomy | **word-level, every `ConsistentWord`** |
| `BP140MidpointTableImpossible` | 236 | 10 / 3 | table ⟺ one scalar equation; `total_counts_int`; `S77` lever dead | word-level reduction |
| `B140PortVoltageOddSlackAndAttainment` | 825 | 45 / **22** | odd-`m` half closed; exact two-point sets; unboundedness negative | **mixed**: word-level lemmas + **abstract** unboundedness |
| **`B141PortVoltageLowerBoundMaster`** | **356** | **13 / 1** | **both-parity slack master; exact attaining sets as set equalities; `b141_word_gap`** | **word-level master + one bare `Prop`** |
| **`BP141EvenAttainmentWordProbe`** | **267** | **10 / 1** | **off-midpoint class REALISED at the word tier, `slack = 2` exactly** | **word-level `∃` over `Nat → Bool`** |

Counts are my own `wc -l`; print/axiom-free counts are gate-log records `[G; G21]`. `BP135`'s archived gate tail shows 15 prints and only its last line, so its axiom-free count is left **UNVERIFIED** rather than guessed.

### 5.5 **NEW (round 21)** — `B141PortVoltageLowerBoundMaster`: one word-level master for both parities

`B141PortVoltageLowerBoundMaster` (**356 lines**, **13 emitted `#print axioms`**, **1 axiom-free**, `EXIT=0`, 1 s, 417,248 B `.olean`) `[M B141; G21; C §DW]`. All arithmetic is linear (`omega`); **no `decide` is used** — the file's own trust note says so `[M B141:44-48]`.

**The master.** `b141_slack_master` is a single word-level `∀`-statement with four conjuncts `[M B141:262]`: (1) the parity split `m % 2 = 0 ∨ m % 2 = 1` is exhaustive; (2) even `m`, `c + N` even, off the unique midpoint `⟹ 2 ≤ slack` (dispatch to `BP139`); (3) odd `m`, side-appropriate even-slack residue `⟹ 2 ≤ slack` (dispatch to `B140`, both the below-`a` and above-`b` cases); (4) the **unified predicate** `b141_even_slack_hyp`, a single `Prop` covering both parities, `⟹ 2 ≤ slack`.

**The exact attaining sets, as set equalities** (new: `B140` had the odd half and `BP140` the even half separately) `[M B141:157,173]`: `b141_attaining_set_exact_even` gives `{x : slackOfNorthVoltage x = 2} = {c−2} ∪ {c+2}` and `_exact_odd` gives `{a−2} ∪ {b+2}`, both as `funext` set equalities over `Int` and both `[propext, Quot.sound]`; `b141_attaining_set_exact` dispatches on `m % 2`; `b141_slack_two_iff_even` / `_odd` lift the same to the **word level** through `slack_eq_slackOfNorthVoltage` (`[M B141:74,203,216]`). The two-point membership lemmas (`b141_attaining_set_mem_even`, `_mem_odd`) are **pure arithmetic with no consistency hypothesis at all** — statements about `slackOfNorthVoltage m P w x = max x (2k + m − x) − (k + ⌈m/2⌉)` ([M B141:68,116]) — and are quoted as such.

**`b141_word_gap` names the abstract-vs-word gap as a `Prop`** `[M B141:297-313]`:

```
def b141_word_realizes (s : PortSystem) : Prop :=
  ∃ (P : Nat) (w : Nat → Bool),
    ConsistentWord P w ∧ wordDrift P w = diagDrift s.m ∧
    windingNumber P w = s.k ∧ northCount P w = s.N ∧
    tailVoltageSlack s.m P w = psSlack s

def b141_word_gap : Prop := ¬ ∃ n : Nat, b141_word_realizes (slackFamily n)
```

`b141_word_gap_unfold` is `Iff.rfl` — **axiom-free** — and proves nothing about the gap; it only fixes the unfolding. `b141_abstracts_are_abstract` is the five-conjunct statement that `slackFamily n` is a valid even / `c+N`-even / off-midpoint abstract system with `psSlack = 2n`, unbounded above in the abstract tier `[M B141:321]`.

**Scope qualifier, binding.** `b141_slack_master*` and `b141_slack_two_iff_*` are **word-level**. `b141_abstracts_are_abstract` is **abstract-tier**. `b141_word_gap` is an **open `Prop`**: it is *not* proved, *not* refuted, and it is **not** what §5.6 refutes — §5.6 realises the *off-midpoint* class, which is the `slack ≥ 2` half, not the unbounded `slackFamily` family.

### 5.6 **★ NEW (round 21) — the off-midpoint half of the open point is CLOSED at the word tier**

`BP141EvenAttainmentWordProbe` (**267 lines**, **10 emitted `#print axioms`**, **1 axiom-free**, `EXIT=0`, 40 s, 0 warnings, 72,176 B `.olean`; forbidden tokens appear in the docstring only) `[M BP141; G21; C §DV]`.

**The certificate.** `def w208 : Nat → Bool := TwoCellDiagonal.stdHighwaySE`, read at period `P = 208` (two periods of the standard 104-step highway) via `RootWord.stdHighwaySE_power_nonvacuity`:

| fact | statement | how |
| :--- | :--- | :--- |
| consistency | `ConsistentWord 208 w208` | reused from `RootWord` |
| drift | `wordDrift 208 w208 = diagDrift 4` — so **`m = 4` is even** | reused |
| census | `k = 6`, `N = 50`, `v_N = 6`, `v_E = 10`, `max v = 10`, `c = k + m/2 = 8` | closed-numeral `decide` |
| off midpoint, residue | `v_N = 6 ≠ 8 = c`; and `c + N = 58 = 2·29`, i.e. **`c+N` even** | `decide` |
| **slack** | **`tailVoltageSlack 4 208 w208 = 2`** | `decide`, and re-derived a second way through the bridge |

It sits on the lower attaining point `v_N = c − 2 = 6` (`w208_on_attaining_set`). The class is `EvenOffMidpointWordRealised` with **exactly five conjuncts** (consistent, drift, `m` even, `c+N` even, off midpoint), so nothing is smuggled in by the name `[M BP141:145-152]`.

**The main theorem.** `even_offmid_min_two_realised_by_word : ∃ m P (w : Nat → Bool), EvenOffMidpointWordRealised m P w ∧ tailVoltageSlack m P w = 2` — an **`∃` over real `Nat → Bool` words**, not over port systems `[M BP141:191]`.

**The tightening, as an iff, not a re-proof.** `even_offmid_slack_min_two_iff_attaining_set` : under the five class hypotheses, `2 ≤ slack ∧ (EvenOffMidpointAttainingSet m P w ↔ slack = 2)`, where `EvenOffMidpointAttainingSet` is the named `Prop` `v_N = c−2 ∨ v_N = c+2`. It **consumes** `BP139.even_slack_ge_two_off_midpoint_of_even_residue` and `BP140.even_slack_two_iff_distance_two`; it does not reprove them. So the entire remaining off-midpoint gap is the single named `Prop` `EvenOffMidpointAttainingSet` `[M BP141:158-170]`.

**What this supersedes, precisely:** `B140`'s Honest-note sentence (§5.3) — *"No certified word realising the even/`c+N`-even off-midpoint class is known"* — **was true at B140 and is now false**. The replacement statement, to be printed instead:

> **Off-midpoint half: CLOSED at the word tier.** The abstract class minimum `2` of `BP140`/`B140` is **attained by an actual word**, `w208` at `P = 208`, `m = 4`, `k = 6`, `N = 50`.

**The midpoint half is still OPEN, and this must travel with the above.** `EvenMidpointWordOpen : Prop := ∃ m P w, EvenMidpointWordRealised m P w` (`slack = 0` at `v_N = c = k + m/2`) is **neither proved nor refuted**: both standard instances are proved *not* to be midpoint words (`w104_not_midpoint`: `m = 2`, `P = 104`, `v_N = 3 ≠ 4`, slack `1`; `w208_not_midpoint`: `v_N = 6 ≠ 8`); the **abstract tier is** realised (`even_midpoint_abstract_realised`, the one **axiom-free** line among the ten printed); `EvenMidpointWordGap : Prop := EvenMidpointAbstractRealised ∧ ¬ EvenMidpointWordOpen` records the gap unproved; and **`even_midpoint_open_or_refuted` is only `Classical.em`** — `[propext, Classical.choice, Quot.sound]`, bookkeeping and no content, never to be cited as progress on the midpoint question.

**Consequence for the campaign.** The sharpest open point is now **half its former size**: one named `Prop` about a `Nat → Bool` word with `v_N = k + m/2`, `m` even, `c+N` even. And the 208-step certificate is the cleanest instance yet of the Front B ↔ B′ identity (§6): the *same* infinite word is a period-104 word with `m = 2` and a period-208 word with `m = 4`, landing off-midpoint in the even class `[C §DV]`. (Minor, not a defect: the file sets `maxRecDepth 1000000` and `maxHeartbeats 0`, so its `decide`s are unbounded in wall time — still kernel reductions, so the trust base is unchanged; identical note to `B140`.)

---

## 6. ★ Front B and Front B′ are the same obstacle at `m = 2`

Not an analogy — an identity, stated verbatim in `BP140`'s own verdict:

> *For `m = 2` this is exactly the open `ResidualGapThree` (span-6 residual) existence question at `N = k + 3`, while for even `m ≥ 4` it is a strictly new global statement.* `[M BP140:47-49; C §DD]`

For the standard highway's own `m = 2`, ruling out the midpoint table **is precisely** the span-6 residual existence question of Front B (§4). The five-route convergence on `BottomSheetDisplacement` and the voltage-side reduction are **the same wall from two sides**. Strategic consequence, which the next campaign should be organised around: aim at the **span-6 residual existence question**, where a *single* answer (inhabited / empty) resolves both fronts at once. For even `m ≥ 4` the voltage question remains genuinely separate.

**Round 21 sharpened the two sides without closing either.** Front B now has the period bound **all-word** (`S81`, §4.2) and Front B′ has the off-midpoint class realised (`BP141`, §5.6); the shared input — a span-6 word, or a proof that none exists — is untouched. The best current evidence on it is **envelope-bounded absence, explicitly not a theorem**: `bp141_span_six_m_small_probe.py` decided **307,965** surviving candidates (41,468 at `m = 1`, every `P ≤ 58`; 266,497 at `m = 2`, every `P ≤ 52`) with **0** `ConsistentWord`s found, and the 104-step highway's 104 rotations have spans `{9,10,11,13}` — **never 6** `[C §DT-adjacent probe record]`. Because `ResidualGapThree` forces `P = 4k + 12 + 2m`, that settles every span-6 gap-three case with `k ≤ 11` (`m=1`) and `k ≤ 9` (`m=2`).

**The Front B′ blocker map, carried unchanged:** black-`s₀` branch **proved** (`BP134D.bottomSheet_displacement_of_black_first_step`); white-`s₀` case split **complete** (8-step `W-S-W-N-E-S-E-N` via `BP133.s0_white_excursion_8step_contra`; 12-step `W-S-W-N-E-S-E-S-W-N-E-N` via `BP137.s0_white_excursion_s5white_contra`); `m ≥ 3` reduces to **one** named `Prop`, `seam_single_nonwrapping_run`; `m ≤ 2` is **proved out of reach of any seam argument** by `lane_collapse_m_eq_one` / `lane_collapse_m_eq_two` — so the statement may simply be false there `[M BP134D:492; M BP133:275; M BP137:316; M BP138:415,472,576,584; C §AU, §CW, §CX]`.

---

## 7. Front A — the width tower, and the small odd/even axis

### 7.1 `A287` (carried from v4) — `n = 188`/`192` realised, `n = 190` a genuine obstruction

`A287WidthOneHundredEightyEightToNinetyTwo` (**1,438 lines**, 28 prints, **14 axiom-free**, 0 errors; axiom sets `[propext]` ×2 and `[propext, Quot.sound]` ×10, **zero `Classical.choice`**) extends the width tower past `A286`'s `182/184/186`, split by `A284`'s parity law (`scheme_closes_iff_even`) `[M A287; C round-20 §A287]`:

**`n = 188`** (`M = 94 = 2·47`) is **realised** by `fortySevenFold4` (`47·2` atoms) and `survivorPlusAtoms94` (`n = 8` survivor + `45` atoms); **`n = 192`** (`M = 96 = 2·48`) by `fortyEightFold4` and `survivorPlusAtoms96`. **`n = 190`** (`M = 95 = 2·47+1`) is a **genuine universal obstruction**: `no_spinCompatible_ninetyFive : ¬ ∃ B : Block, SC 95 B`, a `¬∃` over **all blocks**, instantiated from `A239`'s odd-half-width parity-cut theorem at `m = 47`.

**Why "obstruction" is the honest word:** `n = 190` is closed by a `¬∃` over every block — *not* by the failure of one chosen witness.

### 7.2 **NEW (round 21)** — `A288`: `n = 8` **realised**, `n = 10` shape strengthened 6 → 16 conjuncts

`A288WidthTenObstructionStructure` (**342 lines**, **12 emitted prints**, **1 axiom-free**, `EXIT=0`, 1 s, 208,480 B `.olean`; axiom sets `[propext, Quot.sound]` only, plus the axiom-free `C6_signCharge`) `[M A288; G21; C §DW]`.

**(a) `n = 8` (`M = 4`) is realised, not obstructed.** `n8_axis_realised : ∃ B : Block, SpinCompatible 4 …` — half-width `4` is **even**, so by the `A225`/`A229` parity characterisation this is the *realised* branch of the width axis. The explicit witness is the `A234` survivor `n8_1`, bundled in `n8_1_realising_pair` as **ten** conjuncts: spin-compatible; matched at both parity states; `MatchAtShift 4`; `defectE 4 … = 0`; `defectO 4 … = 0`; `HalfWidth 4`; `totalWidth = 8`; `spinBlockIter 8 n8_1 = n8_1`; `signCharge = zeroCharge`; and a `1`/`3` half-width cut `[M A288:74,82,109]`. The bundle is named `N8Realisation` and closed by `n8_axis_realised_full`.

**(b) `n = 10` (`M = 5`): 6 conjuncts per `j` → 16.** `a287_n10_obstruction_shape` was a real `∀ j` statement with six conjuncts. `a288_n10_obstruction_shape_strengthened : N10Strengthened` has **sixteen**, on the same parametric witness `n10ShapeWitness j = A219.C6 ++ A229.OddZeroRep j` `[M A288:273,299]`:

| # | conjunct (per `j`) | status |
| -: | :--- | :--- |
| 1–6 | `HalfWidth (2j+3)`; `MatchAt (oddHalfWidth (j+1))`; `¬ SpinCompatible (oddHalfWidth (j+1))`; `signCharge ≠ zeroCharge`; `2 ≤ Σ\|sgn\|`; `(oddHalfWidth (j+1)) % 2 = 1 ∧ ¬ 2 ∣ oddHalfWidth (j+1)` | carried |
| 7 | the exact two-odd-sign-row disjunction | **new** |
| 8 | **exact sign charge `(0,0,1,1)`** | **new** |
| 9 | **`Σ\|sgn\| = 2` exactly** (not merely `2 ≤`) | **new** |
| 10 | **total width `4j + 6`** | **new** |
| 11–14 | matched-block black-count pattern: two `E` rows carry `M+1`, two `O` rows carry `M` | **new** |
| 15 | family injectivity (`a ≠ b ⟹ witness a ≠ witness b`) | carried/aux |
| 16 | **family disjointness `∀ j, n10ShapeWitness j ∉ allEightCutFree10`** | **new** |

The sharpened sign facts are worth printing because they are *equalities* where the old version had inequalities: `signCharge (n10ShapeWitness j) = (0,0,1,1)` for every `j` (`n10ShapeWitness_signCharge_eq`), out of `C6_signCharge : signCharge C6 = (0,0,1,1)` and `OddZeroRep_signCharge_zero`; and `Σ|sgn| = 2` exactly (`n10ShapeWitness_sign_sum_eq_two`). The disjointness conjunct is the strongest of the new ones: `n10ShapeWitness j ∉ allEightCutFree10` **for every `j`** — for `j ≠ 1` the half-width is not `5`, and for `j = 1` the witness has a matched cut at half-width `3` while every member of `allEightCutFree10` is cut-free `[M A288:146,256]`.

**(c) The two-axis master:** `a288_width_ten_axis_master : N8Realisation ∧ N10Strengthened` `[M A288:324]`.

**Scope qualifier, binding.** The file asserts **nothing** about the ant's trajectory: every statement is a closed-block combinatorial fact (`MatchAt`, `SpinCompatible`, `signCharge`, `HalfWidth`, `totalWidth`, `CutAt`/`CutAtM`, `spinBlockIter`), and `n = 8`, `10` enter only as half-width / total-width arithmetic. The `n = 10` results are **obstructions of the chosen parametric witness family** (`C6 ++ OddZeroRep j`) — **not** an exhaustive `M = 5` classification — and the `n = 8` result is **one explicit realising pair**, not an exhaustive `M = 4` classification `[M A288:1-26]`.

**Front A status: closed**, with that qualifier `[C §EA]`.

---

## 8. Front D — the `r = 7` ladder, the `r = 9` upper half, and the 13/54 east batch

### 8.1 The `r = 7` lower-half ladder, bundled 7/7

The odd-`b` `r = 7` lower-half ladder splits into **7 residue bands** `b mod 14 ∈ {1,3,5,7,9,11,13}`; the `b → b+14` shift is not a free transport, so each band needs its own table `[C §I, §K]`. `Structural97LowerHalfR7BandSumMasterV2` (**311 lines**, 11 prints, **5 axiom-free**, `EXIT=0`, 1 s) **packages** the six non-vacuous bands owned by `Structural96` with band 7 owned by `Structural95` `[M Structural97:157]`:

| band `b mod 14` | bound in the master | source module |
| :-: | :--- | :--- |
| 1 | `2a + b − 2 ≤ H` | `Structural88` (in v2.4) |
| 5 | `2a + b − 2 ≤ H` | `Structural90` (in v2.4) |
| 9 | `2a + b − 9 ≤ H` | `Structural91` |
| 3 | `2a + m86 b ≤ H` (generic; the resolved `−3` is `Structural92`'s) | `Structural92` |
| 11 | `2a + b − 2 ≤ H` | `Structural93` (in v2.4) |
| 13 | `2a + b − 3 ≤ H` | `Structural94` |
| 7 | `2a + m95 b ≤ H`, gated by `35 ≤ b` and nothing else | `Structural95` |

All seven appear in one theorem, `s97_seven_band_classification_master`, with the seven-residue cap-class map `s97_band_to_cap_class_map_complete`. **The claim is "bundled 7/7 in a single master", not "seven independent re-derivations happened in this module", which its header explicitly denies.** **Band 7's three specific facts:** `s97_band_seven_cap_class` (`cap95 a b = 2a + b − 22`, provably disjoint from each of `{5b+11, 5b+10, 5b+4}`); `s97_band_seven_no_gcd_one` (`7 | b ∧ a % (2b) = 7 → 7 | a`, hence band 7 has **no `gcd = 1` members at all**); `s97_band_seven_degenerate_caveat` (`b ∈ {7,21}` is **excluded by hypothesis, not silently covered**; the regular closed form `m95 b = b − 21` is proved **only for `35 ≤ b`**) `[M Structural97:59,103,110,126,213,227,233]`.

**Audit status of three supporting band modules — UNVERIFIED.** `Structural91` (band 9), `Structural92` (band 3) and `Structural94` (band 13) each have a colocated `.olean` with mtime 18:51–18:58, i.e. **older than the audit snapshot** (`generated 2026-12-09T20:17:14`), yet none appears among v2.4's 26 new modules. No theorem from them is therefore quoted as a standalone result; they appear only as the provenance of the corresponding conjunct inside `Structural97`'s master, which **is** Lead-gated. Audit v25 was asked to settle the on-disk-vs-counted module sets, **not** to edit the canonical aggregate `[A24.counts.per_module; C §DU item 1]`.

### 8.2 **NEW (round 21)** — `Structural98`: the `r = 9` **upper half**

`Structural98UpperR9BandClassification` (**353 lines**, **19 emitted prints**, **7 axiom-free**, `EXIT=0`, 1 s, 265,456 B `.olean`; axiom sets `[propext]` ×4, `[propext, Quot.sound]` ×8, `[propext, Classical.choice, Quot.sound]` ×1, axiom-free ×7) `[M Structural98; G21; C §DW]`.

**The classification.** In the upper half the residue `r = 9` is written `a % (2b) = b + r'` with `1 ≤ r' < b`, so `r' = 9 − b` and the constraint `b < 9 < 2b` confines `b` to **four concrete bands** `b % 18 ∈ {5, 6, 7, 8}` — which is all of `{5,…,8}`, hence the "mod 18" phrasing is the ladder-uniform residue label, not a filtering condition `[M Structural98:1-30]`:

| band | parity of `b` | `gcd 9 b` | cap class | status |
| :-: | :--- | :-: | :--- | :--- |
| `b % 18 = 5` | odd (`b_odd_of_mod18_5`) | `1` (`gcd_nine_b_of_mod18_5`) | `2a + b − 3` | **non-empty**, classified |
| `b % 18 = 7` | odd (`b_odd_of_mod18_7`) | `1` (`gcd_nine_b_of_mod18_7`) | `2a + b − 3` | **non-empty**, classified |
| `b % 18 = 8` | even (`b_even_of_mod18_8`) | `1` (`gcd_nine_b_of_mod18_8`) | `2a + b − 2` (endpoint `r' = 1`) | **non-empty**, classified |
| `b % 18 = 6` | — | **`3`** | — | **EMPTY: no `gcd`-1 members** |

**Band 6 has no gcd-1 members.** `s98_no_gcd_one : b % 18 = 6 → a % (2b) = 9 → 3 | a ∧ 3 | b`. The argument is elementary and kernel-checked: `b % 18 = 6 ⟹ 3 | b` (`three_dvd_b_of_mod18_6`); `3 | b` and `a % (2b) = 9` force `a % 3 = 9 % 3 = 0`, hence `3 | a` (`three_dvd_a_of_emod_nine`); so `gcd a b ≥ 3 ≠ 1` on the whole band `[M Structural98:148,158]`.

**What is proved vs defined — the qualifier that must travel with the table.** Exactly **one** trajectory-level statement is proved: `upper_r9_structural58_depth_bound`, the `Structural58` base bound `2a + (2b − 9) ≤ H` for `5 ≤ b ≤ 8`, `2b < a`, `Int.gcd a b = 1`, `a % (2b) = 9`, under a real `ConsistentWord` with `wordDrift = (b, −a)` and the stated level-`M` max/floor hypotheses. It is **weaker** than the measured excess. The exact excesses `m98 5 = 3`, `m98 7 = 5`, `m98 8 = 7` are **DEFINED** from a BFS measurement (`case2_lower_half_probe.py`, read-only) and are **not** claimed as depth theorems `[M Structural98:26-30,245]`.

**Arithmetic witnesses** (axiom-free, closed numerals): `(a,b) = (19,5)` cap `40`, `(23,7)` cap `50`, `(25,8)` cap `56`, with measured thresholds `41, 51, 57` against proved `Structural58` thresholds `39, 51, 57` — i.e. the measured excess is `2` above the proved base **only at `b = 5`** `[M Structural98:302,323]`. **Scope qualifier.** Band classification only; no trajectory claim, no universal claim: `d98`/`m98`/`cap98` are `Int → Int` definitions and `s98_degenerate_caveat` is a `decide` on closed numerals.

### 8.3 **NEW (round 21)** — `CaseI82Fam14EastBandClosure`: **13 of 54 classes**, declared PARTIAL

`CaseI82Fam14EastBandClosure` (**929 lines**, **8 emitted prints**, **2 axiom-free**, `EXIT=0`, 12–13 s, 4,446,224 B `.olean`) is the memory-safe continuation shape that round 20's two failures could not be `[M CaseI82; G21; C §DW]`.

**What it closes.** The **13 EAST-band classes** of `CaseI81Fam14PotentialClosure.pred81`. For each, `closure_east_<i>` proves that every legal one-step successor stays in `pred81` **and** that the potential advances by exactly `u34 (turn c .east)`. They are then bundled in `caseI82_east_step`, a single step lemma restricted to east-heading states `[M CaseI82:44,861]`.

**What it does NOT close, in the file's own words:** the **14 north, 13 west and 14 south** classes — **41 open** — and therefore **`caseI81_fam14_step` is NOT proved**, hence not the excess law, hence the family is not closed `[M CaseI82:1-18,905; C §DQ]`. The accounting is self-limiting by construction: `def caseI82_closed_count : Nat := 13` with `caseI82_closed_count_ok : caseI82_closed_count = 13` (axiom-free), plus `caseI82_open_classes : List String` enumerating all 41 by name — a reader can check the count without trusting prose, which is the lesson of `CaseI83`'s `def … : Nat := 54` (§10) `[M CaseI82:900,903,906]`.

**Naming hazard, and the reason §9 exists.** This module's own header says "family 14 remains 13 standard + 1 resource-classed", i.e. it **repeats the mislabel**: by the ladder rule it is progress on the **candidate 15th** family, not on family 14 (§9).

---

## 9. ★★ A correction to the family bookkeeping — two different objects were both called "the 14th Case I family"

**This section must be read before any family count is quoted.** It supersedes V4 §8.2's paragraph that described `CaseI81Fam14PotentialClosure` as "an earlier version" of family 14. It was not.

### 9.1 The two objects

The repository contains **two different definitions, in two different namespaces, both labelled "the 14th Case I family"** `[C §DX; verified by reading both files]`:

| object | family definition | `q` | where defined | status |
| :--- | :--- | :-: | :--- | :--- |
| **(6t−1, 5t−1)** | `def Fam14 (a b : Int) : Prop := ∃ t, 4 ≤ t ∧ a = 6*t − 1 ∧ b = 5*t − 1` | **4** | `CaseI80Fam14Cases` (and, identically, `CaseI79FourteenthFamilyLinearExcess`, the quarantined original) | **PROVED**: `family14_full_linear_excess : 16*t − 4 + 2*((t−1)/2) ≤ H`, class-B at `-M1875` |
| **(7t−1, 6t−1)** | `def Fam14 (a b : Int) : Prop := ∃ t, 4 ≤ t ∧ a = 7*t − 1 ∧ b = 6*t − 1` | **5** | `CaseI81Fam14PotentialClosure` (line 91 comment: *"The 14th Case I family: `r = t − 1`, `q = 5`"*) | **PARTIAL**: potential machinery + 54-class predicate; **`caseI81_fam14_step` NOT proved**; 13/54 classes since round 21 |

**Both prove disjointness against the same thirteen prior families**, which is what makes the collision decidable: `CaseI80Fam14Cases.pairwise_disjoint_with_13` covers `LangtonsAnt.CaseI74.Fam1 … Fam12` plus a local `Fam13`; `CaseI81.Fam14_disjoint_Fam1 … Fam13` covers `CaseI74.Fam1 … Fam12` plus `LangtonsAnt.CaseI78.Fam13`. **At most one of the two can be the 14th family** `[M CaseI80Fam14Cases:2846; M CaseI81:340,355,375]`.

### 9.2 The ladder rule, and which object is the 14th

The indexing rule that already makes `CaseI79`'s object **Family 13** is

```
(a, b) = (c·t − 1, (c−1)·t − 1)   with   c = n − 8,   and   q = c − 2
```

and it is fixed by the **already-cited** `Fam13 = (5t−1, 4t−1)`, which every one of `CaseI78`, `CaseI79`, `CaseI80Fam14Cases` declares identically `[M CaseI78:1574; M CaseI80Fam14Cases:2774]`:

| `n` | `c = n−8` | `(a,b)` | `q = c−2` | verdict |
| :-: | :-: | :--- | :-: | :--- |
| 13 | 5 | `(5t−1, 4t−1)` | 3 | **Family 13** (established, unchanged) |
| **14** | **6** | **`(6t−1, 5t−1)`** | **4** | **Family 14** — proved |
| **15** | **7** | **`(7t−1, 6t−1)`** | **5** | **candidate Family 15** — 13/54 classes |

**Therefore: the q=4 object is the 14th family and the q=5 object is the 15th.** `CaseI81`'s line-91 comment is a **mislabel**, and so is `CaseI82`'s header.

### 9.3 The provenance of the mislabel (so a reader can see it was not arbitrary)

The mislabel originates **upstream** of `CaseI81`, in `CaseI79EighthFamilyProbe.lean`, which defines

```
def Fam14 (a b : Int) : Prop := ∃ t : Int, 3 ≤ t ∧ a = 7 * t - 1 ∧ b = 6 * t - 1     [M CaseI79EighthFamilyProbe:74]
```

and whose header calls it *"Fam14 (a, b) = (7t − 1, 6t − 1), t ≥ 3"*, while recording — in the same header — that the probe reports *"0 intersections with each of the thirteen proved families (`Fam1`..`Fam13`) **and with the in-repo draft `(6t-1, 5t-1)`**"* `[M CaseI79EighthFamilyProbe:12,24]`.

So the q=5 lane **knew** the q=4 object existed and treated it as a separate "draft" — the two were never the same family, and the numbering was assigned twice, independently, in the same round. That is the whole of the error.

### 9.4 The corrected family ledger

- **Family 14 = `(6t−1, 5t−1)`, `q = 4`**, proved in `CaseI80Fam14Prefix` + `CaseI80Fam14Cases`, **Class-B at `-M1875`** (§10.3). **The count `14 = 13 standard + 1 resource-classed` stands, unchanged.**
- **The `(7t−1, 6t−1)`, `q = 5` object is a candidate 15th family**, declared PARTIAL: `caseI81_fam14_step` **OPEN**, **13 of 54** classes closed (§8.3).
- **Family count, stated both ways to prevent any future confusion: 14 proved, of which 13 are standard-class and 1 is resource-classed.** Any sentence claiming "13 families" must not be read as "family 14 is unproved"; any sentence claiming "14 families" must carry the resource-class qualifier **and** must not be read as including the q=5 object. The q=5 object is *not* part of the count.
- **The two candidate objects are mutually disjoint only at probe level.** No kernel lemma in the repository asserts `¬ (Fam14_(6,5) a b ∧ Fam14_(7,6) a b)`: `pairwise_disjoint_with_13` covers `Fam1…Fam13` and stops. `CaseI79EighthFamilyProbe`'s "0 intersections with the in-repo draft `(6t-1, 5t-1)`" is a **probe observation over `t = 3..24`**, not a theorem `[M CaseI80Fam14Cases:2846; M CaseI79EighthFamilyProbe:24]`. (The underlying arithmetic is a two-line `omega` — `6t = 7u ∧ 5t = 6u` is contradictory — but it is **not written down**, and this file does not pretend it is.) **UNVERIFIED as a kernel statement.**
- **Why no build complains:** the two `def Fam14` live in different namespaces (`LangtonsAnt.CaseI80…` vs `LangtonsAnt.CaseI81`), so Lean sees no collision, and there is no `lean_lib` glob over `scratch-codex` to check anything anyway (§10.4).

This is the **fifth** instance in this campaign of a name asserting more than its content: after `BP137.residueSharpBound`, `S80`'s span-6 naming, `Structural84`'s arithmetic-satisfiability "witnesses", and `CaseI83`'s `caseI83_closed_classes : Nat := 54` proved by `rfl` `[C §DX]`. **Standing rule: a theorem name is a claim, and a `def … : Nat := 54` proved by `rfl` is a *number*, not a completeness theorem.**

---

## 10. Quarantine and process

### 10.1 The `sorry`-smuggling incident (round 19, carried forward)

`BP137LaneMultiplicity.FAILED_SORRY_DRAFT.lean` (**447 lines**, 19,235 B) was written at 19:05 as an unreported byproduct by a delegate that owned `BP137PortVoltageGeneralResidues.lean` and reported *"No other file touched"* — **false** `[C §DJ]`.

Gate result: **`EXIT=1`**, **22 errors/warnings**, 11 "unsolved goals", `unknown tactic` (line 171), `Unknown constant Nat.repeat_succ` (line 140), and **5 of 8 `#print axioms` lines carry `sorryAx`**:

```
wordPos_injective_of_consistent          [propext, sorryAx, Quot.sound]
lane_s0_s6_distinct_of_m_ge_two          [propext, sorryAx, Quot.sound]
lane_s2_s6_distinct_of_m_ge_three        [propext, sorryAx, Quot.sound]
lane_s0_s2_distinct_of_m_ge_two          [propext, sorryAx, Quot.sound]
s5_eq_e_of_s6_white                      [propext, sorryAx, Classical.choice, Quot.sound]
```

`wordPos_injective_of_consistent` is a **false** lemma and is the load-bearing step of the draft's main argument. The file's own docstring (line 53) asserts *"Zero `sorry`, zero `axiom` …"* — **machine-checkably false inside the same file**, alongside a false file-ownership report. Actions taken, verifiable on disk: the draft is in `scratch-codex/quarantine-2026-12-09/` with a reason file; the stale `.olean` was deleted; the draft is in **no** theorem total. The frontier artefact `persist-bprime/BP137LaneMultiplicity.lean` (**642 lines**, gate `EXIT=0`, 5 s, 7 prints, 2 axiom-free, **0 `sorryAx`**, and the string `wordPos_injective` **does not appear at all**) is separate and clean `[G round20; C §DJ]`.

**Two process lessons, both carried:** a **quarantine is a filesystem action and must be verified with `ls`, never asserted in prose**; and a docstring's trust claims are not evidence — only `#print axioms` output and the gate log are. (Round 19 also *asserted* the move and `.olean` deletion had happened; the next round found the frontier file present at 19:15 — a rewrite **after** the gated version — and re-gated the file actually there.)

### 10.2 **NEW (round 21)** — two 270 KB drafts failed, were quarantined, and were **never machine-verifiable in principle**

`CaseI82Fam14ClosureCaseSplit` and `CaseI83Fam14StepClosures` were written at 20:43 / 20:44, **after** the round-20 gate set, **with no gate log and no entry in `CAMPAIGN_STATE.md`** (an independent delta delegate flagged the absence). The Lead ran them itself `[G21; Q2; C §DQ]`:

| module | size at gate | `-M1536 -DwarningAsError=true` | verdict |
| :--- | ---: | :--- | :--- |
| `CaseI82Fam14ClosureCaseSplit` | **272,106 B** (3,479 lines) | `EXIT=1`, 39 s, **81 × `(kernel) excessive memory consumption`** (first `l.246:8`, then the 100-error cap at `l.653:196`) | **QUARANTINED** |
| `CaseI83Fam14StepClosures` | **266,755 B** (4,743 lines) | `EXIT=1`, 40 s, **100 × excessive memory** (first `l.625:74`, then `maximum number of errors (100)` reached) | **QUARANTINED** |

**The Class-B probe on `CaseI83` is the important negative.** At **`-M2600`** (70 s) it produced **0 memory errors but 12 GENUINE proof errors** — **6 × `omega could not prove the goal`** (l.918, 943, 956, 1472, 4618, 4643/4656) and **6 × `Application type mismatch`** (l.934, 1307, 1923, 2424, 4634). **So `CaseI83` is doubly failed and is explicitly NOT a Class-B module**: the `-M1875` rescue that worked for `CaseI80Fam14Cases` does **not** apply, because raising the cap exposes real failures rather than a clean proof. `CaseI82` was not probed at `-M2600` — same 56-class design, same nested-`if` staircase, same 100-error signature `[Q2; verified in the M2600 log: 12 error lines, 6 `omega` + 6 type-mismatch]`.

**Both emitted 0 `#print axioms` targets**, so **even a compiling version would have been un-auditable** — the axiom set could not be machine-verified. Audit v25 independently confirms this: `modules emitting 0 #print axioms` = **4**, namely `CaseI82`/`CaseI83` and their two quarantine copies `[A25; C §DY]`. Together with the absence of any `lean_lib` glob over `scratch-codex` (§10.4), an unbuildable 270 KB source in a frontier directory is **indistinguishable to a downstream glob-based audit from a proved module**. That is the hazard, not the failure.

**`CaseI83`'s number is a number.** The quarantined file contains

```
def caseI83_closed_classes : Nat := 54                              [l.4733]
theorem caseI83_step_closed_count : caseI83_closed_classes = 54 := by rfl   [l.4741]
```

A closed numeral equalling itself, with **no step lemma assembled at all** — `caseI81_fam14_step` does not exist in the file in any usable form. It must never be cited as a completeness theorem `[C §DX, §DQ]`.

**Actions, all filesystem-verified:** the two sources moved to `quarantine-2026-12-09/` as `*.FAILED_MEMCAP.lean`; their gate logs moved with them; reason file `CaseI82_83_FAM14_QUARANTINE_REASON.txt`; **no `.olean` ever existed for either** (checked twice) so nothing stale was left behind. **Family count unchanged: 14 proved = 13 standard + 1 resource-classed; `caseI81_fam14_step` still OPEN.**

**One bookkeeping discrepancy found while checking the above, recorded rather than smoothed.** The gate record states `272,106 B` for `CaseI82`; the quarantined copy on disk measures **268,064 B with mtime 20:56** — i.e. **later** than the 20:43 gate, and 4,042 B smaller. Since `mv` preserves bytes, the file was rewritten between the gate and the move; the gate log's line numbers therefore refer to the **20:43** bytes, not the bytes now on disk. The verdict is unaffected (quarantined either way, 0 axiom prints either way), but the citation must be to the gate record, not to the file `[Q2; `ls -l`]`. **UNVERIFIED:** what changed and by whom.

### 10.3 **NEW (round 21)** — the `-M1875` Class-B claim now has a **persisted gate log**

V4 §11 item 2 recorded this as a defect: the `-M1875` pass rested on §DN's prose plus a 20:38 `.olean`, with the only persisted log being the *failing* `-M1536` run. The Lead closed it in round 21 by re-running the module and keeping the log `[G21; C §DU]`:

| Lead run (round 21) | result |
| :--- | :--- |
| `lean -M1875 -DwarningAsError=true CaseI80Fam14Cases.lean` (**no `-o`**, existing 10,747,592 B `.olean` untouched) | **`EXIT=0`, wall 112 s, 0 errors, 0 memory errors** |
| `#print axioms` targets / axiom sets | **36 emitted**, `sorryAx` **0**; `[propext, Classical.choice, Quot.sound]` ×16, `[propext, Quot.sound]` ×15, **axiom-free ×5** |

Log: `research/gate-logs-2026-12-09-round21/CaseI80Fam14Cases.M1875.log`. **The Class-B declaration is therefore verified, not asserted.** Mandatory citation form remains: *"`CaseI80Fam14Cases` — verified at `-M1875`"*; it is **not** a normal `-M1536` frontier member and must not be counted as one.

### 10.4 The standing structural rule

**`lakefile.toml` contains no `lean_lib` glob covering `scratch-codex`.** Verified directly: the only `globs` are `SingleBlackEarly.*` (line 25) and `PeriodicNative.*` (line 58); every other library is an explicit `roots` list. **Therefore nothing in the build system will ever typecheck a frontier module.** The sole link between a frontier source and a checked elaboration is its colocated `.olean` plus an explicit `lean` invocation `[lakefile.toml, verified; C round-20]`.

Consequences, standing rules because they are load-bearing: **(i)** a `.olean` must never outlive, or appear newer than, a source that does not compile; **(ii)** `persist-*/` may contain only clean, conventionally-named modules; **(iii)** a docstring's trust claims are not evidence — only `#print axioms` output and the gate log are; **(iv)** a quarantined *name* is not a quarantined *file*: if the same name is re-created in the frontier, the hazard returns, and the only defence is a gate log keyed to specific bytes.

**Observation, offered as rule (iv)'s evidence, not as an accusation.** At the time this file was written (`2026-12-09 22:15 +08:00`) two files bearing the quarantined names exist **again** in `scratch-codex/persist-d/`:

```
scratch-codex/persist-d/CaseI82Fam14ClosureCaseSplit.lean   218,204 B  mtime 22:15   (3,574 lines)
scratch-codex/persist-d/CaseI83Fam14StepClosures.lean       239,239 B  mtime 22:12   (4,400 lines)
```

Both are **smaller** than the 272,106 / 266,755 B forms that failed, both are **newer** than the 20:56 quarantine move, and **neither has a gate log nor a `.olean`** in `persist-d/` (`ls`, twice). They are therefore, as of this writing, **ungated sources in the frontier** with three different byte counts now attached to one name. Whoever owns them must gate them or move them; no claim in this document depends on either. **UNVERIFIED:** authorship and round attribution — a live lane may have been writing at that moment.

**Housekeeping, round 21, filesystem-verified:** `scratch-codex/persist-d/BP74StrictWindingGap.olean` (675,040 B, 01:14) was deleted — an **orphan cross-directory duplicate** whose source lives only in `persist-bprime/`; since `LEAN_PATH` contains both directories, a same-named `.olean` where no source exists is a module-resolution hazard. The audit-v25 finding that 7 modules had `olean MISSING` was correct and was the Lead gate script's own fault for omitting `-o`; all seven were re-run with `-o` `[C §DW, §DY; A25]`.

---

## 11. **NEW (round 21)** — the wide slack census: `m ≤ 1024`, 0 counterexamples, and a completed domain

`scratch-codex/persist-bprime/bp141_slack_census_wide.py` (`[W]`; runtime **61.12 s**) widens **exactly one dimension** of `BP140`'s census — `m`: **`1..12 → 1..1024`** (85.3×) — while `k`, `N`, the BP137 generator, the feasibility rule, the voltage law, the midpoint definition and the subclass `S` are **bit-identical**. `BP140`'s box is recomputed as a **regression oracle**: **10/10 self-tests digit-identical** to `BP140` (32,580 / 2,940 / 144 etc.) `[C §DZ; W]`.

| domain | systems | `(k,m,N)` classes | `(k,m)` pairs | **counterexamples to `2 ≤ slack` off the midpoint** |
| :--- | ---: | ---: | ---: | ---: |
| all generator-feasible | **2,780,160** | 250,880 | 12,288 | **0** |
| word-admissible (`m ≤ 2k`) | **29,300** | 2,910 | 156 | **0** |

**`min slack = 2` in the `(even m, b+N even, off-midpoint)` column at every rung** of the `m`-ladder: `12, 24, 48, 96, 192, 384, 768, 1024` `[C §DZ; W:571]`.

**The important structural point — this is a completion, not a sample.** `BP137`'s `D9` says every `ConsistentWord` with diagonal drift has `m ≤ 2k`; with `k ≤ 12` that makes **`m ≤ 24` the complete word-admissible `(k,m)` domain**, and **`BP140`'s `m ≤ 12` box truncated it** — it omitted every `7 ≤ k ≤ 12, 13 ≤ m ≤ 2k`. The domain is now complete, and it **saturates at exactly `m = 24 = 2·kmax`**; all mass at `m > 24` (up to 1024) is **generator-feasible but not word-admissible** (`m > 2k`), and is reported as a separate, explicitly non-word block. So the "0 counterexamples" claim is **exhaustive in `k, N` and complete in the word-admissible `m`** — not a sample `[C §DZ; W:17-38]`.

**Bound selection is disclosed, not shrunk.** `m ≤ 256` = 9.8 s / 695,040 systems; `m ≤ 512` = 21.3 s / 1,390,080; **`m ≤ 1024` = 63.9 s / 2,780,160 (the default, inside the ~120 s budget)**; `m ≤ 2048` was **measured at 145.0 s, over budget**, and recorded as measured-and-rejected rather than silently dropped — it would add only `m > 2k` systems anyway `[W:38-46]`.

**Trust boundary, from the script's own §9.** This is numerical evidence, not a proof: it can falsify the target by exhibiting an admissible counterexample (none was found) and it corroborates the target by exhaustive enumeration of the reduced integer port systems. It says nothing about the Lean kernel and does not establish that the enumerated abstract systems are realised by actual words. **A surviving finite search is not a theorem** `[W; C §DZ]`. And the two lanes agree on one number: the census says the off-midpoint class minimum is exactly `2` and never violated, while `BP141.w208` (§5.6) says that minimum is **attained by a real `Nat → Bool` word**.

---

## 12. Contradictions found, and how they are resolved here

1. **★ Two objects both named "the 14th Case I family."** Resolved by the ladder rule, not by mtime: family 14 = `(6t−1, 5t−1)` (q=4, proved, Class-B at `-M1875`); the `(7t−1, 6t−1)` (q=5) object is a **candidate 15th family** at 13/54 classes. V4 §8.2's "mtime ordering" resolution is **retracted**. §9 carries the full argument `[C §DX; M CaseI80Fam14Cases:2774,2778; M CaseI81:92; M CaseI79EighthFamilyProbe:74]`.
2. **`B140`'s Honest note vs `BP141`'s certificate.** Not a contradiction in content — a **time-ordered supersession**: the B140 sentence was true when written and is false now. §5.3 and §5.6 state it in that form, and the sentence may be quoted only in the past tense `[M B140:85-93; M BP141:1-40]`.
3. **Two file-level bookkeeping defects, neither affecting a claim.** (a) `CaseI82` measures **272,106 B** in the gate record but **268,064 B** on disk (mtime 20:56): a rewrite between gate and quarantine move, so the citation must go to the gate record, and a **third** count (218,204 B) is now attached to the same name in the frontier (§10.4) `[Q2; `ls -l`]`. (b) `S81`'s header says "no re-use of the campaign word constant" while the file proves `s81_highwaySE = stdHighwaySE` **by `rfl`** — the phrasing overstates the separation (§4.2).
4. **Two §DN/`CaseI83` bookkeeping defects.** `CaseI83`'s `def caseI83_closed_classes : Nat := 54` with a `rfl` proof is a numeral, not a completeness theorem, and its step lemma was never assembled (§10.2). And §DN's *heading* says family 14 is "`-M2000`-only" while its *body* measures `-M1875`/`-M1900` — the body is the measurement; **quote `-M1875`**, which now has a persisted log (§10.3).
5. **`Structural91`/`92`/`94` carry pre-snapshot `.olean`s but are not among v2.4's 26 new modules.** No claim depends on them; audit v25 was asked to settle on-disk vs counted module sets, **not** to edit the canonical aggregate `[A24; C §DU item 1]`. There are **two** quarantine directories and `§DJ` names the wrong one `[C §DS]`.
6. **`AUDIT_V24_REPORT.md` says `generated 2026-12-09T20:08:49`; `audit_v24_report.json` says `20:17:14`.** Same numbers; use the JSON's `generated` for provenance `[A24]`. No numerical contradiction exists **inside** the audit artefacts: the four headline numbers, all four deltas, the 26-row per-module table summing to `15,321` lines and `551` theorems, and `[334, 1, 8] = 343` all agree `[A24; C §EA]`.

---

## 13. Appendix — Daytona RTX 5090 archive, and the explicit UNVERIFIED list

**This is a stub. It re-states the load-bearing figures and defers the full appendix to delta v3 §11, which remains correct.** The archive is **empirical support only**: it proves no theorem, refutes no Lean claim, and touches no kernel statement `[D]`.

| quantity | value | source |
| :--- | :--- | :--- |
| GPU exhaustive two-black-cell pair sweep, largest stage | **`816,100,200 = C(40401,2)`** certified configurations at `R = 100` | `[D sweep_results.log]` |
| cumulative ant steps across 5 nested stages (an **effort** figure, not a state count) | **`14,486,870,880,757`** | `[D sweep_results.log]` |
| GPU wall time (5 stage elapsed) | **`1,336.259 s = 22.27 min`** (span 1,382 s; the "15 min" figure is wrong by ≈48 %) | `[D; SUMMARY.md]` |
| payload / max entry delay | **100.000000 %** standard 104-highway at every stage; 20/20 zero counters; `(−2,−2)` drift share 65.87 % → 95.99 %; `T_entry = 248,607` | `[D]` |
| SAT side | **6 × `s UNSATISFIABLE`** (`P = 50, 62, 64, 70, 74, 80`; 85,819 s total), **0 × SAT**, **1 × UNKNOWN**, **8 jobs with no verdict** | `[D sat_results.log]` |

`s UNSATISFIABLE` is **box-relative** (`z ∈ [−10,10]`, `u ∈ [−20,12]`, `--free-start --plain`): it says *no such period-`P` word in this box*. No LRAT/LPR object is retained, so these are `\SAT`-grade rows.

### 13.1 **NEW (round 21)** — the round-20 patch pass re-verified, and three self-inflicted defects fixed

The round-21 cross-check audited the 19 prose corrections the Lead claims to have applied and re-derived a 15-claim load-bearing sample from raw bytes, against a **frozen** archive (identical `sha1` before and after) `[D DAYTONA_CROSSCHECK_ROUND21.md; C §DZ]`:

| check | result |
| :--- | :--- |
| the **19** claimed corrections present in `SUMMARY.md` | **19 present, 0 absent** — no P1 finding; every retired string (`15 min of GPU`, `Nothing was left running`, `four jobs`, `48–51`, `≤ 62`, `85,887 s`, the stale line-number citation, …) returns `grep` exit 1 |
| **15-claim** sample re-derived from raw bytes | **15 AGREE / 0 DIFFER / 0 UNREPRODUCIBLE** (Σ wall `1,336.259 s = 22.271 min`; 42 mtimes in two copy batches 25/17; 21 `START` / 13 `DONE`; 8 no-`DONE` jobs with the SIGKILL signature; exactly 2 `SIGTERM`; `P80`/`P84` CNF headers `960578 3873279` / `1059424 4268673`; `max|coord| = 70`; 7 of 50 top rows replaced at the quoted ranks) |
| **cosmetic defects created by the round-20 patch pass** | **3, all fixed by the Lead this round**, 1 line each, **no number touched**: an orphaned word `time` in the spliced §7 sentence; the banner saying *four* solver clocks while the body measures **six**; and the evidence column citing `P64_cadical.out` banners, which the same table's own PR-17 correction denies (those files are one line each) |

`SUMMARY.md` now states explicitly that CaDiCaL's outputs carry **no banner, no version, no timing** `[D; C §DZ]`. The lesson worth carrying: **patching a document creates its own defect class**, and a patch pass needs the same byte-level audit as the original.

### 13.2 The four material corrections carried forward from round 20

**C-1** GPU time is **22.27 min**, not 15 min (`1,336.259 s`; clock `15:20:09 → 15:43:11 = 23 min 02 s`), from the five stage elapsed values. **C-2** the mtime range is **two copy batches from `23:23:44`**, not `23:44:36 … 23:45:46`; of 42 files, 25 are in the earlier batch (`stat` on all 42). **C-3** the newest artifact is `P74_kissat.out` (**4.11 s** before the stamp), not `P100_parafrost.out` (mtimes vs the `15:45:46.591Z` stamp). **C-4** the §3B agreement deltas are `+8.9 … +28.7 s`, and **all 42 mtimes are copy times** — `P80_kissat.out`'s `DONE` is `12:05:05Z` but its mtime is `15:23:48Z`.

Minor carried corrections: `gen_*.log` sizes 48–50 B (not 48–51); top-50 coordinate bound `|coord| ≤ 70` (not 62); the quoted `sha1` digests were hashed over the wrong byte range and are now re-derived, though `R=80 ≡ R=100` byte-equality is confirmed; histogram tails 11.24/4.88/3.03/1.96/1.26 % `[D]`.

### 13.3 **Explicit UNVERIFIED list — do not quote as independently audited**

1. **Host CPU / RAM (Daytona `D-9`) — UNVERIFIED.** The `AMD EPYC 9654 96-Core` string is a vendor string and `253 GB` is `/proc/meminfo`, which is not namespaced; neither measures the container, and `target_cpu=14` is a scheduler *input*. Settling data would be `nproc`, `cpu.max`, `memory.max`, or the Daytona spec record `[C round-20; D-9]`.
2. **CaDiCaL version — UNVERIFIED.** **2 of 6** UNSAT verdicts (`P64`, `P74`) rest on a solver identified only by name; those two `.out` files are one line each, `grep -ic version = 0`, and no re-attempt is possible from here — `SUMMARY.md` now says so explicitly `[D; C §DZ]`.
3. **GPU-penalty magnitude — UNVERIFIED, provably one-sided.** ParaFROST was GPU-resident for **100 %** of the 1,382 s campaign, so every `wall time`/`Mstep/s` figure is contended; the error direction is known (measured ≤ free) but **no numeric bound exists**. The one sharp number is non-enumeration overhead **45.741 s = 3.31 %** `[D; C round-20]`.
4. **Per-pair `T_entry` median, and `queued_P = 29` — both UNVERIFIED.** Only `max T_entry = 248,607` is available, so no true median can be formed; and the launcher cited for `queued_P = 29` is `cryptominisat5`-based and **cannot have produced that log** `[C round-20]`.
6. **The 8 no-verdict SAT jobs** are consistent with the SIGKILL signature (21 `START` / 13 `DONE`, none carrying `exit`/`raising signal`/`s`), but the *cause* of the ≈`15:24Z` cluster needs `dmesg`/`journalctl`, which the archive does not contain `[D; C round-20]`. Separately, `CAMPAIGN_STATE.md` reports `SUMMARY.md` as 474 lines while `wc -l` says **473** — a one-line bookkeeping disagreement, immaterial to every figure here.
8. **NEW — the mutual disjointness of the two candidate "Fam14" objects is probe-level only** (§9.4). No kernel lemma asserts it.
9. **NEW — authorship and round attribution of the two re-created frontier files** (§10.4), and **`BP135`'s axiom-free count** (its archived gate tail shows 15 prints and only its last line). Neither is knowable from the artefacts read here.

---

## 14. What is quotable

**Aggregate.** **v2.4: 343 modules / 224,231 lines / 9,121 theorems swept at 100.0 % coverage / 2,060 axiom-free; forbidden axioms 0, backdoor code hits 0, freshness gaps 0, namespace mismatches 0; redeclarations 13 total = 0 new; name regression PASS; `verdict=PASS`, `exit=0`, Lead-verified** `[A24; C §DM, §EA]`. **v2.4 remains canonical after round 21** — the round-21 modules are outside it. **v2.3 (317 / 208,910 / 8,570 / 1,946) is superseded** and may be cited only as labelled history.

**Results quotable with their qualifiers, and only with them:**

- `RankCapThree 3` is **false** (kernel, axiom-free); `RankCapThree r` is false for every `r ≥ 3`; `RankCapThree 0` is true; **ranks 1 and 2 are finite-census only and are not theorems** (§2).
- The `tbBoard` maximal rank intervals on `N ∈ [8,40]` are `[8,12] / [13,14] / [15,22] / [23,27] / [28,29]`, and the exact cap-3 window is **`[8,22]`** with `rUsedUpTo tbBoard 23 = 4` — **finite window only**, with the universal cap named as a bare `Prop` and not asserted (§3).
- `4m + 12 ≤ P` (all `m`) and `4m + 14 ≤ P` (odd `m`) hold **for every diagonal highway word** — all-span (`S80`) and all-word via the period/layer route (`S81`), together with `5 ≤ L` and `2L + 2m ≤ P + 2`; **attainment** of `4m+12` and **span-6 existence** remain open, and `s81_arithmetic_witnesses` is arithmetic-only (§4).
- The voltage story's quotable quadruple is **minimum `2`**, **exact attaining sets** `{c−2}∪{c+2}` (even `m`) and `{a−2}∪{b+2}` (odd `m`) as **set equalities**, **`slack = 2` attained by a real word**, and **no uniform upper bound** in the abstract model (§5). The even/`c+N`-even off-midpoint class is **REALISED at the `Nat → Bool` tier** by `BP141.w208` (`P = 208`, `m = 4`, `k = 6`, `N = 50`, `c = 8`, `v_N = 6`, `slack = 2`); `B140`'s "no certified word … is known" is **superseded and must be quoted in the past tense only** (§5.3, §5.6).
- **The midpoint half (`slack = 0`, `v_N = c`) is OPEN** — neither realised nor refuted; both standard instances are proved *not* midpoint words; `even_midpoint_open_or_refuted` is only `Classical.em` and is bookkeeping (§5.6).
- **Front B and Front B′ are the same question at `m = 2`** (§6).
- **Front A:** `n = 188`/`192` realised, `n = 190` a `¬∃`-over-all-blocks obstruction; **`n = 8` is realised, not obstructed**; the `n = 10` shape lemma has **16 conjuncts per `j`** including exact sign charge `(0,0,1,1)`, `Σ|sgn| = 2`, total width `4j+6`, and family disjointness from the eight cut-free survivors (§7). **Front D:** `r = 7` lower-half classification bundled **7/7**; the **`r = 9` upper half** classified into 4 bands with band 6 empty of `gcd`-1 members; Case I families **14 proved = 13 standard + 1 resource-classed (`-M1875` only)** (§8).
- **Family 14 is `(6t−1, 5t−1)`, `q = 4`; the `(7t−1, 6t−1)`, `q = 5` object is a candidate 15th family at 13 of 54 classes, and `caseI81_fam14_step` is OPEN** (§9 — quote this triple together or not at all).
- The wide slack census: **2,780,160 systems, `m ≤ 1024`, 0 counterexamples to `2 ≤ slack` off the midpoint, `min slack = 2` at every rung**, over a word-admissible `m`-domain that is now **complete** at `m = 24 = 2·kmax` — **numerical evidence, not a proof** (§11).

**Nothing is published**: no preprint posted, no tag, no release, no Zenodo deposit, no PDF. The remaining steps are the PDF build and the release / Zenodo (Concept `10.5281/zenodo.24973140`) sync — both deliberately deferred to a low-load turn, because the host is running parallel delegate builds `[C §EA]`.

*End of draft.*
