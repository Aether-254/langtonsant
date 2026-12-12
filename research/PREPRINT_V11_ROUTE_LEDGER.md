# Preprint v11 — Appendix R: the route-failure ledger

**Lane:** F10, round 28 (paper / route-ledger). **Owned file:** this one only.
**Snapshot:** `2026-12-10 03:52 +08:00`. Every number below is a byte measurement taken at
that second on this checkout (`release/v0.1-2026-12-08`), not a paraphrase of a report.

**Scope, stated first because it is the point of the document.** This ledger covers **rounds
≤ 27**. Round 28's sibling lanes (`S96`+, the `CaseI91` non-vacuity `∃`, any new `P`-ladder
step) were **still running** while it was written; **nothing of round 28 is in here**, and
nothing here may be cited as round-28 output. Where a round-27 artifact moved after the
round-27 record was written, the bytes at `03:52` win and the earlier reading is recorded
beside it (§6.5, §6.6).

**What it is for.** The preprint has been absorbing negatives as prose asides — "the
structural route did not work", "the counting corridor is closed", "the port tier is
retired". Prose asides are unfalsifiable and un-reusable. This appendix states, per front,
**which routes are dead, by what theorem, and what that licenses**, so a future lane cannot
be dispatched onto a killed route and a referee can check the kill instead of the claim.

**What it is not.** Not a release: no preprint posted, no tag, no GitHub Release, no Zenodo
call, no DOI touched, no `.lean`/`scripts/` file written or built, no `lake build`, no `gh`.
`10.5281/zenodo.24973140` appears only where the round-27 record already named it as a
readiness item.

## 0. How to read this ledger

### 0.1 Scope tags (identical to `PREPRINT_V10_DELTA_V9.md` §0)

`[K]` kernel theorem · `[K0]` kernel, axiom-free · `[KD]` kernel whose content is a finite
`decide` · `[O]` open `def … : Prop` · `[E]` external computation, outside the kernel ·
`[P]` port-system / abstract-integer tier, **not** a `Nat → Bool` word · `[F]` failed artifact.

**`def : Prop` is never counted as a theorem here.** Round 27 produced two ratios with a `def`
in both halves (`[S91]` "6/6", `[S92]` "12/12"); §6.3 retracts the second, §5.3 states the
rule. Every module prints four numbers: theorems, `#print axioms` directives, printed
**theorems**, `def : Prop` obligations.

### 0.2 Citation key — every key resolves to a path, an mtime and an md5 prefix

Two same-named artifacts with opposite verdicts have coexisted on disk (`CaseI91` at
`0b34fae7` and `9a347010`, §6.5), so **no module is cited by bare name anywhere in this
document**; the key is the citation, and §9 carries full 32-hex digests and byte sizes.

| key | path | mtime | md5 (8) | lines | thm | prints | `def:Prop` |
| :--- | :--- | :--- | :--- | ---: | ---: | :-: | :-: |
| `[S90]` | `scratch-codex/persist-b/S90PrunedEnvelopeKernelSlice.lean` | 12-10 02:36 | `d59b84bf` | 2,810 | 100 | 100 | 2 |
| `[S91]` | `scratch-codex/persist-b/S91SeamFluxContradiction.lean` | 12-10 01:59 | `dc66ace4` | 250 | 5 | 6 | 1 |
| `[S92]` | `scratch-codex/persist-b/S92SeamCountingLawSharp.lean` | 12-10 02:14 | `b9050fb9` | 401 | 16 | 12 | 1 |
| `[S93]` | `scratch-codex/persist-b/S93PrunedEnvelopeKernelSliceP24.lean` | 12-10 02:57 | `99b2c171` | 2,235 | 63 | 63 | 2 |
| `[S94]` | `scratch-codex/persist-b/S94SeamDisplacementMonotone.lean` | 12-10 03:04 | `b87bee3b` | 493 | 15 | 13 | 5 |
| `[S95]` | `scratch-codex/persist-b/S95SeamLayerPhaseCountExact.lean` | 12-10 03:05 | `6e2b6452` | 309 | 14 | 15 | 1 |
| `[A293]` | `scratch-codex/persist-a-width/A293WidthTenCutClassification.lean` | 12-10 01:54 | `ede5543d` | 330 | 23 | 23 | 0 (+1 `abbrev`) |
| `[A294]` | `scratch-codex/persist-a-width/A294BlockAppendCertificate.lean` | 12-10 03:01 | `1b69dcd9` | 344 | 22 | 22 | 1 |
| `[B144]` | `scratch-codex/persist-bprime/B144PortVoltageFiniteWindowGate.lean` | 12-09 23:17 | `4b44a911` | 363 | 17 | 13 | 0 |
| `[B145]` | `scratch-codex/persist-bprime/B145EvenMidpointLayerBalanceReduction.lean` | 12-09 23:58 | `9c0d1c10` | 200 | 7 | 7 | 1 |
| `[B146]` | `scratch-codex/persist-bprime/B146PortVoltageWindowInduction.lean` | 12-09 23:56 | `fa899e50` | 285 | 17 | 11 | 2 |
| `[B147]` | `scratch-codex/persist-bprime/B147MidpointRefutationFamily.lean` | 12-10 01:12 | `97d1641f` | 448 | 31 | 31 | 2 |
| `[B148]` | `scratch-codex/persist-bprime/B148PortVoltageLowerBound.lean` | 12-10 02:00 | `713c0a9a` | 403 | 22 | 22 | 3 |
| `[B149]` | `scratch-codex/persist-bprime/B149PvUpToWordDescent.lean` | 12-10 02:54 | `5a54e85c` | 178 | 8 | 8 | 0 |
| `[R136]` | `scratch-codex/persist-c/Round136RankOneUnconditional.lean` | 12-10 02:14 | `f54082e7` | 346 | 12 | 12 | 2 |
| `[R137]` | `scratch-codex/persist-c/Round137RankUsedWordDescent.lean` | 12-10 03:04 | `66452e22` | 416 | 15 | 15 | 2 |
| `[CI91]` | `scratch-codex/persist-d/CaseI91SeventeenthFamilyClasses.lean` | 12-10 03:34 | `9a347010` | 2,352 | 60 | 60 | 0 |
| `[CI91b]` | `scratch-codex/persist-d/CaseI91bSeventeenthFamilyClassesTail.lean` | 12-10 03:29 | `2ed100ba` | 551 | 11 | 11 | 0 |

`thm` counts **all** `theorem`/`lemma` declarations at line start, `private` included, so the
gap from `prints` is *all-declaration* coverage; §6.6 gives the public-only number wherever
the two differ.

### 0.3 Gate-record key — and why six modules have no verdict

Round-27 gate artifacts were **not** archived into a `research/gate-logs-…-round27/`
directory. They live beside the modules, and round 26's in
`research/gate-logs-2026-12-09-round26/` (13 `.summary` + 13 `.lean.log`). A `.summary`
without `EXIT=` is **not** a verdict — round 27's defect class 4 — and it fires six times:

| module | gate artifact | `EXIT=` | axiom rows | `.olean` mtime vs source |
| :--- | :--- | :-: | :-: | :--- |
| `[S90]` `[S91]` `[S92]` `[A293]` `[B147]` `[B148]` `[R136]` | `round26/<stem>.summary` (`e286af1e`, `c0beeb7d`, `43f22c22`, `a9560d30`, `df73b1cd`, `5464e650`, `05a98779`) | **0** | rows = prints | equal-second / built |
| `[S93]` | `S93….lean.log` (`119d1173`, 4,557 B) | **absent** | 63/63 | `03:24` > `02:57` |
| `[S94]` | `S94….lean.log` (`b8f0cad1`, 1,235 B) | **absent** | 13/13 | `03:07` > `03:04` |
| `[S95]` | `S95….lean.log` (`a62b9d2c`, 1,375 B) | **absent** | 15/15 | `03:11` > `03:05` |
| `[A294]` | `A294….lean.log` (`c4707278`, 1,694 B) | **absent** | 22/22 | `03:06` > `03:01` |
| `[B149]` | `B149….lean.log` (`8e02193a`, 803 B) | **absent** | 8/8 | `02:56` > `02:54` |
| `[R137]` | `R137….lean.log` (`6e435f04`, 1,404 B) | **absent** | 15/15 | `03:09` > `03:04` |

Read the last six in both directions: their logs cover the **whole** printed set (row count =
print count, 0 `error:` lines, 0 `sorryAx`) and each `.olean` is newer than its source, so
each module really built after its last edit — but no `EXIT=` and no `md5_before/md5_after`
pair exists for any of them, so content is fully covered and the verdict is not recorded.
That distinction keeps this ledger from laundering a failure or discarding a pass (V9-C9).

## 1. Table 1 — retired routes

| # | front | route, as it was stated | verdict | killing declaration |
| :-: | :--- | :--- | :--- | :--- |
| R1 | B | "seam flux law ⇒ contradict `[B145]`'s layer balance ⇒ `False`" | **dead** (tier argument) | `[S91]`:125 |
| R2 | B | "the displacement ladder: displacement ⇒ the black-`v` case dies" | **re-encoding** | `[S94]`:360 |
| R3 | B | "count the seam phases; the count pins the non-wrapping run" | **closed** | `[S95]`:108, `:210` |
| R4 | B′ | "port voltage descends; find the constant and a window induction" | **tier retired** | `[B148]`:158, `[B146]`:102, `[B149]`:75 |
| R5 | A | "every `n = 10` block is uncuttable, so blocks compose" | **false** | `[A294]`:267, `:251` |
| R6 | B | "raise the survivor scan until it closes the emptiness theorem" | **extends, never closes** | `[S93]`:2150, `:2161` |
| R7 | C | "sharpen the rank-1 corridor into a new obstruction" | **restatement** | `[R137]` `…_obstruction_sharpened` |

### R1 — Front B, structural census comparison (`[S91]`): dead by a **tier** argument

**Route as stated.** Seam ⇒ quantitative identity ⇒ contradict `[B145]`'s
`EvenMidpointLayerBalance` ⇒ `False` independently of `[S84]` (round 27's Best-of-N route A2).

**Killing declaration.** `[S91]`:125 `s91_residual_even_midpoint_iff_m_le_three` — under
`ConsistentWord P w`, `0 < m`, `wordDrift P w = diagDrift m`, `ResidualGapThree P w`:
`EvenMidpointLayerBalance m P w ↔ m / 2 = 1`.

**Mechanism.** `EvenMidpointLayerBalance` is the *global count comparison* `lE = lN + m/2`,
and `BP129.gap_three_forces_branch3B6_surviving_subcase` already pins `lE = 2`, `lN = 1`
**before any seam hypothesis is mentioned** — the theorem's hypothesis list is `(h, hm, hd,
hk)`, with no seam variable in the statement and none in the proof. The seam is an *ordering*
statement: **which** phases sit on layer `B + 1` before `s₆`. The route therefore dies for a
reason that generalises: **a census quantity cannot be contradicted by an ordering quantity.**

**Licenses.** The printable negative — *the seam prefix is orthogonal to `[B145]`'s layer
balance, because that balance is settled by the residual census alone* — plus `[S91]`:184 (no
`m ≥ 4` on the residual) and `[S91]`:211 (the balance predicate takes both truth values on
`stdHighwaySE`, `m = 0` balanced, `m = 2` not: never vacuous).

**Does not license.** “No structural contradiction exists at the seam.” One comparison target
is eliminated; the file names its own successor, which R2 proves *equivalent to the open
problem*. **Gate.** 250 lines, 5 theorems, 6 directives = 5 theorems + the `def : Prop`
`s91_residual_word_open`; `EXIT=0` (`c0beeb7d`, 1 s); two axiom-free rows = **1 theorem + 1
`def`**, so the axiom-free *theorem* count is 1.

### R2 — Front B, the displacement ladder (`[S94]`): **equivalent** to `¬ ResidualGapThree`

**Route as stated.** Three inputs (`BottomSheetDisplacement` + a two-fold lane census +
stable-time run monotonicity) combine into one named implication — the missing input.

**Killing declaration.** `[S94]`:360 `s94_blackV_obligation_iff_not_residual`:
`(ResidualGapThree P w → ¬ BP127.Branch3B6BlackVCase P w) ↔ ¬ ResidualGapThree P w`.

**Mechanism.** Forward: `BP129.gap_three_forces_branch3B6_surviving_subcase` gives
`ResidualGapThree → Branch3B6BlackVCase`, so ruling the black-`v` case out *under the residual*
rules the residual out; reverse: trivially true. Both directions are three lines, so **the
"single named implication" is a restatement of the original open problem** — a re-encoding
costing 493 lines and five obligation `def`s.

**Licenses** — the part not to throw away with the route:

| declaration | what it actually gives | weight |
| :--- | :--- | :--- |
| `[S94]`:232 `s94_staircase_transverse_to_drift` | staircase net displacement sits on layer `−1` and is never a multiple of `(m,−m)`, so `(0,−1)` is the minimal transversal | **real geometry**, and it explains why the earlier `SameClass (diagDrift m)` counts could not see the seam |
| `[S94]`:248 `…_bottomSheetDisplacement_iff_netX_zero` | `BP130.BottomSheetDisplacement ↔ staircaseNetX = 0` under two layer hypotheses | **a normal form**: a prose obligation becomes a computable `Int` equation |
| `[S94]`:303, `:322` | the ordering/parity inputs are one fact | **identity of names** (§2) |
| `[S94]`:331 `s94_seam_implies_rank_odd` | seam ⟹ rank-odd; converse **open** | a strictness, stated not assumed |

**Does not license.** "Displacement implies the kill" — that implication *is*
`¬ ResidualGapThree`. And `[S94]`:379 `s94_blackV_false_of_three_inputs` is a **schema**:
conditional on an uninhabited antecedent (`ResidualGapThree` has no known word at any
`P ≤ 26`) and a ~20-hypothesis configuration bundle. It is not a word.

**Gate.** 15 declarations (13 public + `private` `rk_lt`, `layer_step`), 13 prints, 5
`def : Prop` at `[S94]`:264–295 (`LaneTwoFold`, `RunReachesGate`, `RunMonotone`,
`BottomSheetKillInput`, `BlackVKill`), none printed, none assumed; log 13/13 rows, 0 errors, 2
axiom-free; **no `.summary`** (§0.3).

### R3 — Front B, the counting corridor (`[S95]`): closed, and the closure is the result

**Route as stated.** "Count the seam-layer phases; the count pins the non-wrapping run."
Three rounds were funded on that sentence.

**Killing declarations, in order.**

1. `[S95]`:108 `seamPhaseCount_eq_visit` — `seamPhaseCount P w = visitCountOnLayer P w
   (botLayer P w + 1)` **`: = rfl`**. The seam count *is* a `List.filter` length; "seam" adds
   nothing the layer index did not say. A second `rfl` bridge
   (`seamPhaseCount_eq_layerPhases_length`) does the same against `S42.layerPhases`.
2. `[S95]`:162 `s95_seam_count_exact` — `seamPhaseCount = upDepartures(B) +
   upDepartures(B+1)` from the drift **alone** (no `ConsistentWord`, no residual, no
   `BotOccupied`, no displacement): `[S92]`:290 `s92_visit_B1_exact` re-proved in seam
   vocabulary, as the lane says in its own docstrings.
3. `[S95]`:210 `s95_whiteS_seam_eq_m_iff_botOccupied` — under the residual,
   `whiteSouthOnLayer(B+1) = m ↔ S42.BotOccupied m P w`.

**Mechanism.** The total is a *telescoping identity of a layer table*: three lemmas of the form
"the phases on a layer are the departures that enter it", summed — conservation of flow across
a cut, true for any layer of any word with diagonal drift. The white `S → W` sub-count, the
quantity the run needs at `m`, is **exactly** bottom-layer lane saturation: a strictly extra
predicate.

**Licenses.** The corridor is closed: **no counting statement remains to be found.** Total:
unconditional and definitionally `[S92]`'s. Sub-count: an `↔` with `BotOccupied`. The
residual degree of freedom is therefore one predicate, and R2 proved the route that would
have consumed it is `¬ ResidualGapThree` itself. Three lanes, three vocabularies, one
obligation — now a proved statement about the corridor.

**Does not license.** "`BotOccupied` is dischargeable", or "`m ≥ 3` is decided":
`[S95]`:230 `s95_seam_unconditional_open` is a bare `def : Prop`, printed ([O]), never
asserted. The real residue is small and **attained** — `[S95]`:247
`s95_seam_std_highway_attainment` evaluates `seamPhaseCount 104 stdHighwaySE = 7 = 2 + 5` at
`botLayer = −1`, the file's only inhabited instance.

**Gate.** 14 theorems + 1 printed `def` = 15 directives; 3 axiom-free (`seamPhaseCount_eq_visit`,
`seamPhaseCount_eq_layerPhases_length`, `s95_arithmetic_witnesses`); 15-row log complete;
**no `.summary`**.

### R4 — Front B′ ("port voltage"): the **whole tier is retired** after five modules

**Route as stated.** "A port potential descends; prove a positive descent constant, a window
induction, a lower bound on the tail slack." Five modules were funded: `[B144]`, `[B145]`,
`[B146]`, `[B148]`, `[B149]`.

| module | declaration | why it is definitional, not a theorem about ports |
| :--- | :--- | :--- |
| `[B148]`:158 | `turnVoltageUpTo_descent_one` — `V_N − V_{N+1} = 1`, "`c = 1`, tight and parameter-free" | `turnVoltageUpTo` is `rightCount − leftCount`, a difference of unit counts; a descent *is* a `−1` step **by the successor recursions** (`[B148]`:89–130 unfolds `BP70.rightCount_succ`/`leftCount_succ` and evaluates two `if`s). The step size of a walk whose steps are unit counts is 1. |
| `[B146]`:102 | `window_step` — `bound` on `[n,n+len]` + successor `≤ bound` ⇒ `bound` on `[n,n+len+1]` | the proof is `omega` plus `[B144]`:225 `pvUpTo_mono`, i.e. `List.filter` length monotonicity. The "window induction" is arithmetic about a monotone count. |
| `[B149]`:75 | `b149_pvUpTo_no_strict_descent` — `∀ w N, ¬ (pvUpTo w (N+1) < pvUpTo w N)` | `pvUpTo` counts ports that carried nonzero voltage inside `[0,N)`; a count over a growing interval is monotone in the index **in the same breath as its definition**. |

**What survives.** `[B149]`:86/95 `b149_pvUpTo_ceiling_absorbing` (`_le`) — once the count
reaches 4 it stays 4, ceiling `[B144]`:247 `pvUpTo_le_four` (`portList.length = 4`) — made
**non-vacuous** by `[B149]`:110/`:123` on a real word (`0 → 1 → … → 4`); `[B144]`:291
`standard_window_contiguous` (`∀ N, 7 ≤ N → N ≤ 104 → pvUpTo = 4`) on the certified highway;
`[B147]`:370 `b147_highway_pow_refuted`, a family of **real words** refuting the even-midpoint
balance (§3, T5).

**Does not license.** (i) "Port voltage for Langton's Ant descends." (ii) Any use of
`b146_full_lower_bound_open` or `b148_wrapping_run_word_open` — both stay [O], not restated
here. (iii) Re-dispatch onto the tier: the admission rule is §3.1.

**Why the tier could not work.** `pvUpTo` — the quantity two of the five modules are about —
appears **zero** times in `[B148]`, whose word tier is the *signed* `turnVoltageUpTo` and whose
abstract tier is an arbitrary `Nat → Nat` with unit steps ([P]), explicitly "no claim about any
particular word". The vocabulary never connected to a word (`grep -c pvUpTo` = 0).

**Gate.** `[B144]` 17 declarations / 13 prints (unprinted public: `turnVoltageUpTo_zero`,
`pvUpTo_mono_of_le`); `[B145]` 7/7; `[B146]` 17 declarations, 11 prints, 2 `def : Prop`
unprinted; `[B148]` 22/22 with `EXIT=0` (`5464e650`, 6 s), 1/22 axiom-free; `[B149]` 8/8,
log-only. None of the five is `[F]`: the *tier* is retired, the *modules* passed their gates.

### R5 — Front A, width-universality: **false**, refuted from inside the family

**Route as stated.** "Every `n = 10` block is uncuttable (`NoCutBelow 5`), therefore
uncuttable blocks concatenate: `uncuttable ++ uncuttable = uncuttable`." Three rounds were
spent carefully *not* saying it because it was unproved.

**Killing declarations.**

* `[A294]`:267 `not_width_universal_uncuttable : ¬ ∀ B, NoCutBelow 5 B`, refuted by
  **`[A293]`'s own witness** — `[A293]`:166 `n10CutOneWitness := appBlock A219.B2 A234.n8_1`
  with `[A293]`:169 `n10_cut_one_witness_M : CutAtM 5 1 n10CutOneWitness` by `decide`. The
  refutation comes from the module whose family verdict `[A293]` establishes.
* `[A294]`:251 `matched_append_not_uncuttable` — for **all** widths, two matched positive-width
  halves concatenate to something **cut at the seam**: the predicate is not closed under
  concatenation, so no append lemma of the hoped-for shape exists.
* `[A294]`:242 `cut_free_not_preserved_by_appBlock` — the concrete inhabited instance
  (`A232.cf10_1`, `A232.cf10_2` cut-free, concatenation cut at half-width 5), with
  `[A294]`:198 `cutFree_implies_noCutBelow_five` bridging the predicates.

**Mechanism.** `CutFree` says “no matched *prefix*”; a concatenation's seam is a *cut*
(prefix **and** suffix), and two matched halves each contribute one side, so the seam is
matched by construction — cut-freeness is an interior property and concatenation creates a new
interior point.

**Licenses.** Front A's ceiling sentence: the family-relative verdict over
`allEightCutFree10` (8 of the 48 recorded survivors of the width-10 census) is **the ceiling,
not a way station**, and any future Front-A text that says "width-universal" is **wrong by
theorem**, not merely unproven.

**Does not license.** "Composition is impossible in Front A." It is not: `[A294]`:292
`checkBlock_union` proves `checkBlock P lo mid = true ∧ checkBlock P mid hi = true →
checkBlock P lo hi = true` — the recorded-missing append/union lemma **for S86's blockwise
certificate**, a different predicate that really does compose — and `[A294]`:151
`cutAtM_seam` proves the seam cut is *forced* by two matched halves. So: composition holds
for the certificate predicate and fails for cut-freeness; the lane claims no credit for the
two wrappers `matchAt_appBlock` / `spinCompatible_appBlock`, and neither does this ledger.

**Gate.** 344 lines, 22 theorems, 22 prints, `EXIT` absent (log 22/22 rows, 0 errors, 0
`sorryAx`), `Classical.choice` **unused across all 22 rows**, 3 axiom-free (`concatAll_nil`,
`cutFree_implies_noCutBelow_five`, `not_width_universal_uncuttable`). Both directions are
inhabited by `∃`: `[A294]`:276 `a294_allEightCutFree10_inhabited`, `:280`
`a294_allEightN8_inhabited`.

### R6 — Front B, the survivor scan (`[S93]`): it **extends and never closes**

**Route as stated.** "The pruned-envelope slice proved emptiness at `P = 22` conditionally;
raise `P` and the conditional strengthens until it is enough."

**Killing declaration.** `[S93]`:2150 `s93_complete_24 : Prop` ([O]) —
`survivorComplete 24 12 survivors24`, i.e. the `2^24 = 16,777,216`-word enumeration the census
did in Python. `[S93]`:2157 `s93_no_consistent_word_24` is a **`def : Prop`** too; the proved
theorem is `[S93]`:2161 `s93_no_consistent_word_24_of_complete`, i.e. `complete → no word`.

**Mechanism, measured on the file rather than read off its header.** Parsing the literals at
`03:52`: **61 chunk `def`s**, **1,444 masks**, sizes `{24 × 60, 4 × 1}` (1,444 = 60·24 + 4 ✓),
**all distinct**, **max `0xffc108` < 2²⁴**. Chunk theorems `s93_s24_c0…c60_inconsistent`
combine into `[S93]`:2138 `s93_s24_survivors_inconsistent`, and S87's imported `s87_master`
discharges the conditional — so the kernel really checked 1,444 masks, and the antecedent it
needs is *larger* than what it proves.

**The cost law that makes this structural.** Raising `P` multiplies the words to enumerate by
4, while the survivor list must still fit a `-M1536` budget *unless* the prune depth `k` is
deepened: at `P = 24`, `k = 10` → 6,137 masks, `k = 11` → 3,019, `k = 12` → 1,444, with a
24-word `decide` chunk peaking at ~1.22 GB alone (48-word ~1.50 GB, 64-word OOM) over a
~0.96 GB import baseline (`[S93]`:24–42). Both constraints are quantified on **both** sides:
no `P` lets the technique discharge its own hypothesis; higher `P` only moves the `2^P`
enumeration into the antecedent.

**Licenses.** *The survivor scan is a budget, not a barrier: it extends and never closes* —
with a hard number, `P = 24` kernel-checked, conditional, at 1,444 masks / 61 chunks.

**Does not license.** "`P = 24` has no consistent word" (conditional on `s93_complete_24`,
[O], which must be printed), nor "`P = 22` was weaker" (`[S90]`'s 100/100 gate is intact, its
emptiness theorem conditional on `s90_complete_22` for the same reason).

**A credit recorded because it is the opposite of inflation.** Goal (c) asked for a structural
pruning lemma; the lane tested its candidate ("bit 0 forced false") against its own 1,444-mask
list, found it false for **972/1444**, and **shipped no lemma rather than a false one**.

### R7 — Front C, "sharpen the corridor": a restatement recorded as such

**Route as stated.** "Sharpen `[R136]`'s rank-1 corridor into a new obstruction." The theorem
`r137_rank_one_counterexample_obstruction_sharpened` conjoins `3 ≤ undMult s N u v` onto the
corridor and proves it by `omega` from `hneg : ¬ undMult s N u v ≤ 2` — it says
`(¬ undMult ≤ 2) → 3 ≤ undMult` and nothing else, the family of `6 ≤ 104` and `2 % 2 = 0`.
**The corridor is unchanged:** `rUsedUpTo = 1 ∧ 2 ≤ revisitCount ∧ 8 ≤ N`.

**What it licenses.** Only the *other* theorem, which is real:
`r137_counterexample_repeat_arc_even_sep` — from `¬ undMult ≤ 2` alone there exist `t₁ < t₂`
with the same directed arc and even separation, by `mult_rev_zero_or_zero` plus a pigeonhole on
`occIdx` length: one genuine new necessary condition and a 2–100× narrower search. The rest is
parity bookkeeping via `no_reverse_arc`, plus two [O] props that are
`[R91].Rank1UndirectedGate` renamed.

**Gate.** 416 lines, 15 theorems, 15 prints, 2 `def : Prop` unprinted, 3 axiom-free
(`r137_rank_zero_witness`, `r137_rank_one_witness`, `r137_blank_even_sep_witness`), no
`.summary`. Its log was **0 bytes** at the audit's 03:05 snapshot and `1,404 B / 15 rows` at
03:09; both readings are kept in `research/AUDIT_ROUND27.md` §3.8/§4.5 rather than the
convenient one. At `03:00–03:03` five of its theorems carried `sorryAx` in the gate log and
were repaired by `03:04` — the round's class-8 observation, and the reason a source `grep`
cannot be the detector (§5.2).

## 2. Table 2 — names counted as several obligations that are one

**The finding.** The campaign has been budgeting one open obligation as **four** named
obligations. Round 27 proved the identifications; the consequence is a dispatch rule.

### 2.1 The four names, and what each literally says

| obligation | defined at | body |
| :--- | :--- | :--- |
| `BP133.WhiteS0SeventhSuccIsLowerGate P w u e` | `[BP133]`:501 | `nextPhase^7 u = e` |
| `BP136.StaircaseSingleRiser P u e` | `[BP136]`:256 | `seventhSucc P u = e` |
| `BP134P.SeventhSuccRankOdd P w u` | `[BP134]`:401 | `stableRank P w (nextPhase^7 u) % 2 = 1` |
| `BP130.BottomSheetDisplacement P w u e` | `[BP130]`:731 | `(wordPos w e).1 = (wordPos w u).1 ∧ (wordPos w e).2 = (wordPos w u).2 − 1` |

### 2.2 The proved identifications

| pair | theorem | strength |
| :--- | :--- | :--- |
| `BP133` ↔ `BP136` | `[S94]`:322 `s94_whiteS0SeventhSucc_iff_staircaseSingleRiser`, proof `:= Iff.rfl` | **identical Prop** (the `w` argument is inert) |
| `BP136` ↔ `BP134P.SeventhSuccRankOdd` | `[BP136]`'s `staircaseSingleRiser_iff_seventhSuccRankOdd`, lifted by `[S94]`:303 `s94_ordering_inputs_equivalent` (18 named hypotheses) | **equivalent** under the span-6 configuration |
| `BP130` ↔ `staircaseNetX = 0` | `[S94]`:248, two layer hypotheses | **equivalent, with a computable `Int` on the right** — the obligation gets a normal form |
| seam ⟹ `BP134P.SeventhSuccRankOdd` | `[S94]`:331 | **one-way and strictly stronger**; converse open |
| `(Residual → ¬ BlackV)` ↔ `¬ Residual` | `[S94]`:360 | **equivalent** — the kill *is* the open problem |

`BP129` is not a fifth name: `BP129.gap_three_forces_branch3B6_surviving_subcase` is a
**proved implication** `ResidualGapThree → Branch3B6BlackVCase`, and it is the engine that
makes the last row true — if the residual forces the black-`v` case, killing that case *under*
the residual kills the residual. Correct inventory: **three names for one Prop** (`BP133`,
`BP136`, `BP134P.SeventhSuccRankOdd`), **one name with a computable normal form** (`BP130`),
**one proved implication** (`BP129`) whose consequence collapses the kill onto
`¬ ResidualGapThree`.

### 2.3 The consequence, stated as a rule

> **No future lane may be dispatched on `BP133`, `BP136`, `BP130` or
> `BP134P.SeventhSuccRankOdd` separately.** A brief that names one names the ordering family,
> and a theorem proved for one is available to the others. A brief that names `BP130` must
> name the `Int` equation, because that is the form in which it can be computed.


## 3. Table 3 — the definitional vocabulary list, and the rule it buys

**The finding.** Seven quantities were named as if they were structure and then proved to be
their own definitions. Each row is a place where a paper sentence would be *true and
uninformative* — the dangerous failure mode, because it reads as progress.

| # | quantity, as named | where | what it actually is | label |
| :-: | :--- | :--- | :--- | :-: |
| T1 | `[B148]`'s **`c = 1`**, "exact and optimal, parameter-free" | `[B148]`:158, `:168`, `:178` | the granularity of a difference of two unit counts: a descent step *is* `−1` by `rightCount_succ`/`leftCount_succ` | definitional |
| T2 | `[B146]`'s **window arithmetic** (`windowHolds`, `window_step`) | `[B146]`:72, `:102` | `omega` over a monotone count (`[B144]`:225 = `List.filter` length monotonicity) | definitional |
| T3 | `[B149]`'s **`pvUpTo` descent** target | `[B149]`:75 | the *negation* of a descent for a count over a growing interval; monotone by construction | definitional |
| T4 | `[S95]`'s **`seamPhaseCount`** | `[S95]`:108, `:112` | two `rfl` bridges: the seam count is `visitCountOnLayer (B+1)` is `(S42.layerPhases …).length` | definitional (`rfl`) |
| T5 | `[B147]`'s **midpoint family** | `[B147]`:228–252, `:370` | arithmetic on closed counts: `lE = lN = 11k` against `m/2 = k ≥ 1`; periodicity from `b147_leftCount_mul_period` | **count arithmetic** (not `rfl`; no new invariant) |
| T6 | `[B144]`'s **ceiling 4** | `[B144]`:247 `pvUpTo_le_four` | `portList.length = 4`, i.e. the number of headings | definitional |
| T7 | `[B145]`'s **layer-balance reduction** | `[B145]`:83 | an algebraic re-arrangement: `lE = lN + m/2 ↔ northCount = 2·lN + k + m/2` — two spellings of one count identity | definitional (identity) |

### 3.1 The derived rule, and its three corollaries

> **Rule (count monotonicity is free).** Any monotone count of ports, layers or visits is
> definitionally monotone in its index, and therefore **can never yield a descent**. A
> "prove that `f` decreases" commission on such an `f` has a one-line answer, and that answer
> is not mathematics.

1. **A count can only enter an argument as an equality.** `[S92]`:290 `s92_visit_B1_exact` is
   useable because it is a *conservation law* — a telescoping identity across a cut, which
   pins a value. `b149_pvUpTo_no_strict_descent` is not useable because a monotone count's
   monotonicity constrains nothing.
2. **A boundary needs a two-sided statement.** `[S95]`:210's `↔` with `BotOccupied` is
   informative precisely because it converts the sub-count into a predicate that is not a
   count; an inequality would have been free.
3. **The only admissible B′ target is a word-level quantity that is not a monotone count**;
   anything else inherits T1–T3 for free — the admission rule that keeps B′ retired.

## 4. §Daytona — fourth consecutive zero-new-data round

**The archive did not move, and that is now the finding.** Newest file in
`research/daytona-2026-12-08/` is `SUMMARY.md` (35,440 B / 487 lines, md5
`1eceb379e12ad347c877b4c8de565a65`, mtime `2026-12-09 23:01:51 +08:00`) — **byte-identical to
the round-26 baseline**, re-measured at `03:52`; `find … -newer …/SUMMARY.md` returns nothing.
Newest *data* is still `sat-logs/P74_cadical.out` at `2026-12-08 23:45:38`: the newest byte in
the archive is a **consolidation**, not a run.

| class | count | objects |
| :--- | ---: | :--- |
| true UNSAT **with a proof object** (LRAT/LPR/`*.proof`) | **0** | `find` for `*lrat*`, `*lpr*`, `*.proof` → nothing, anywhere |
| box-relative UNSAT, no proof object | **6** | 4 Kissat (`P50` 82,424 B; `P62` 126,323 B; `P70` 164,978 B; `P80` 868,610 B) + 2 CaDiCaL at **16 B each** (`P64`, `P74`), build unidentified (`grep -ic version` = 0) |
| `s UNKNOWN` | **1** | `p104_parafrost.out`, 119,375 B, after 85,619 s |
| no verdict at all | **8** | 6 CPU jobs with 0 `s` lines; `P96_parafrost` 51 B (never started); `P100_parafrost` mid-search at shutdown |

Ledger arithmetic re-verified: 21 `START`, 13 `DONE`, of which 6 are empty-period junk
launches → **15 genuine attempts over 12 distinct CNFs**.

> **A GPU box that has stopped producing is a paused instrument, not a result.**

What a paper may say, and nothing more: *one `816,100,200`-pair radius-≤-100 sweep in which
every pair locked into the standard 104-highway, and a bounded-box SAT campaign with 6
box-relative `s UNSATISFIABLE` verdicts (4 Kissat, 2 CaDiCaL of unrecorded version), 1
`s UNKNOWN`, 8 jobs with no verdict; **no LRAT/LPR was retained, so all six are `\SAT`-grade**,
no verdict is a statement about unbounded words, other drifts, or arbitrary finite initial
sets, and no Lean claim depends on any of it.*

Not citable for: "no highway of period `P` exists"; "`P = 104` has a verdict" (three runs,
zero `s` lines); "the box is alive" (a directory tree cannot say that, either way). The two
surviving prose defects in `SUMMARY.md` (`R23-4`'s `D3` heading, `R23-5`'s self-contradicting
follow-on) are unchanged **verbatim** — byte-identical file, so cite by quotation, never by
line number.

## 5. §Trust base and non-claims

### 5.1 `CaseI91`: 71/71 printed, both modules `EXIT=0` — and **zero kernel witnesses**

On the bytes: `[CI91]` 2,352 lines, md5 `9a347010`, 60 theorems, **60 printed**; `[CI91b]` 551
lines, md5 `2ed100ba`, 11 theorems, **11 printed**; 0 `def : Prop`, 0 `sorryAx`; **71/71**. Both
`.olean` files are newer than their sources (8,312,520 B at `03:36`; 2,659,296 B at `03:37`)
and both `.lean.log` files carry full row sets with 0 `error:` lines.

**Non-claim 1 — the `EXIT=0` verdict is prose, not a gate record.** The only `.summary` on disk
for this module is the 02:49 one: 323 B, `EXIT=1`, `md5_before=md5_after=0b34fae7`, 0 prints,
`lines=2883` — a revision that no longer exists. The split's `EXIT=0` is in the round-27 lead
log and corroborated by the logs (complete rows, no errors, `.olean` newer), but **no `EXIT=`
and no `md5_after` for `9a347010` or `2ed100ba` exists anywhere on this checkout**: content
covered, verdict unrecorded. What would close it: one `.summary` per module with `EXIT=0`,
`errors=0`, `memcap=0`, the current `md5_after`, and 60 + 11 rows.

**Non-claim 2 — non-vacuity is evidence-tier, not kernel.** `[CI91]`+`[CI91b]` contain **zero**
`∃`/`Exists`, and **0 of 60** head rows are axiom-free (53 `{propext, choice, Quot.sound}`, 7
`{propext, Quot.sound}`). Every closure is a `¬`-or-`→` statement whose antecedent a *census*
discharges, not a term; the inhabited instance (`t = 4, L = 35, c = false` for
`case91_E_b1_r1`) is **prose in a report**. What stands behind the 71 theorems is `[E]`:
`research/F8_ROUND27.md` (`f10125eb`, 03:02) reports **60/60** `case91_*` and **12/12**
`case90_*` classes reachable, antecedents instantiated **3,588 + 1,072** times, **0 vacuous**,
reproduced by `scripts/fam17_classes_round27.py` (`4704afbd`, 03:02). A sibling lane is
attempting the first `∃` this hour — **round 28, not in this ledger**; until it lands the honest
grade is `[K]` for the implications plus `[E]` for inhabitation.

### 5.2 `native_decide` / `Lean.ofReduceBool` are **never** used

Across the eleven round-27 lane modules and the five B′ modules the audit's classifiers report
`native_decide_source = 0` and `reduceBool_source = 0`; the non-zero `grep` counts are
**prose**. Every `[KD]` result therefore rests on **the Lean kernel**, not the compiler:
`decide +kernel` on closed numerals and literal mask lists (`[S90]` 100 theorems; `[S93]` 61
chunks / 1,444 masks; `[A293]`'s four `CutAtM` witnesses; `[B147]`'s five `refutedCore`
leaves). No `axiom`, `opaque`, `unsafe` or `implemented_by` appears in any module cited here.

### 5.3 `def : Prop` is counted separately — and "separately" needs one refinement

The round-27 inventory is **12 `def : Prop` + 3 `abbrev : Prop`**, of which **2 are printed**
(`s91_residual_word_open`, `s92_seam_unconditional_open`). The damage a `def`-as-theorem
substitution does is concentrated in the **axiom-free** column: `[S91]`'s gate prints 2 "does
not depend on any axioms" rows, one of which is the `def`, so it contributes 1 axiom-free
theorem, not 2.

**The refinement.** "`def : Prop`" is not one kind of thing. **Statement-shaped, nullary**
defs are the obligations — `s91_residual_word_open`, `s92_seam_unconditional_open`,
`s93_complete_24`, `s93_no_consistent_word_24`, `s95_seam_unconditional_open`,
`b145_midpoint_word_open`, `b146_full_lower_bound_open`, `b147_midpoint_word_open`,
`b148_wrapping_run_word_open`, `r136_*_open` ×2, `r137_*_open` ×2, `BlackVKill` and `[S94]`'s
four input defs — and these are what must be printed or explicitly declared open.
**Parameterised predicate definitions** are vocabulary, not obligations: `[A294]`:177
`NoCutBelow M B`, `[S94]`:264–288's four inputs, `[B147]`'s `isRefutedPoint`, and the `abbrev`
`[A293]`:76 `n10CutVerdict` (discharged by certificate). Counting `NoCutBelow` as open would
pad the obligation list with definitions of terms (§6.4). Both kinds stay out of the theorem
numerator and denominator; only the first may be reported as [O].

### 5.4 `P = 24` is **conditional on `s93_complete_24`**

`[S93]`'s emptiness theorem is not proved; what is proved is
`s93_no_consistent_word_24_of_complete : s93_complete_24 → ¬ ∃ w, ConsistentWord 24 w`, with
the antecedent a `def : Prop` ([O]) standing for a `2^24`-word enumeration. "No consistent word
of period 24 exists", said without the antecedent, is **false as a claim about what this
repository proved**. Same verbatim for `[S90]` at `P = 22` with `s90_complete_22`.

### 5.5 `P ≥ 27` is a **measurement**, not a theorem

`research/BP143_CONSISTENCY_CENSUS_ROUND24.md`: **0 consistent words among all 134,217,664
words of periods `6…26`** — an exhaustive Python computation outside the kernel, its mirror
validated by 153 self-tests. With `ConsistentWord.even`, the campaign's `P ≥ 21` becomes
`P ≥ 27`, i.e. `P ≥ 28`. This is `[E]`: **a measured lower bound on where the first consistent
word can live, not a kernel theorem, and not a statement about any period above 26.** The kernel
floor is `P = 24`, conditional, forever (R6).

## 6. §Corrections this campaign owes the record

### 6.1 The round-26 `pred90` "one over-declaration" is **retracted**: a transcription artifact

Round 26 recorded `pred90` as a correct under-approximation with **one over-declaration** —
the state `(9t−2, South)` in class `S/b1/r1` — explained as the table being slightly wider than
the `cap` window. **That explanation was wrong; the defect was in round 26's own script.**
`scripts/fam17_cap_bfs2.py` (`f160c77e`), `_lo_run_ws` at **line 462** returns
`j * t - 1`, unifying west **and south** bands 0/1 to `1*t − 1`; but `CaseI90…Lean:187` and
`:205` (the band-**1** run-1 clauses) say `t ≤ L − 1*(8*t − 1)`, and only band **0** uses
`1*t − 1`. The bound is one too loose on the `o = t−1` line: on west band 1 the parity conjunct
hides it (`(o+t) % 2 = 0` fails there), on south band 1 it does not (`= 1` holds) — one phantom
state per `t`, exactly the one round 26 reported.

Round 27's lane re-derived the census by **parsing `pred90` out of the `.lean` text** (∨/∧
split plus a recursive-descent linear-form parser), so no hand transcription can enter;
`scripts/fam17_classes_round27.py --diff-round26` prints the 11 affected states, one per
`t = 4…14` (`[(34,'S') r26-only]`, …). **Consequence: `pred90` declares exactly the reachable
set** — over-declared = 0, unreachable = 0, 70/72 classes populated at every `t`, the other two
arithmetically empty only at `t = 4`. The record is upgraded to **exact** and the round-26
sentence is **retracted**, not amended.

### 6.2 The 02:49 "defeq explosion" diagnosis of `CaseI91` was **wrong**

Recorded at 02:49: the `-M1536` failures were "a defeq explosion in `simp [X86]` over symbolic
`t k o`", inferred from the shape of the code. After a test: **an aggregate `-M1536` cap.** The
unsplit 71-theorem file, rebuilt mechanically and gated at **`-M8192`**, is `EXIT=0`, 31 s, 0
errors, 0 cap hits; the same content at `-M1536` gives the 101 `(kernel) excessive memory
consumption` lines. The failing declarations (`c90_r3`, `X86_lowK`) were not *bad* — they were
where the running total crossed the cap. `/tmp/un91.lean` exists (202,426 B, `03:37`) but has
**no `.summary`**, so the correction is **UNVERIFIED at gate grade**; one `-M8192` record closes
it, corroborated by both halves passing at `-M1536` and by the rogue loop's `-M` sweep
(`/tmp/c91_{1536,…,3072}.olean`, 02:29–03:36). **A mechanism asserted from the shape of code is
a hypothesis. Bisect before diagnosing.**

### 6.3 `[S92]`'s "12/12" was a ratio with a `def : Prop` in both halves; true coverage **11/16**

The round-26 log wrote "12/12 prints, 1 axiom-free, 1 bare `def … : Prop`". The file at
`b9050fb9`: **16 theorems (11 public + 5 `private`)**, **12 printed directives** = 11 theorems +
the printed `def s92_seam_unconditional_open`. Public coverage **11/11 = 1.00**;
all-declaration **11/16 = 0.69**, the five gaps being the `private` support layer
(`blackNorthOnLayer_B1_eq_zero`, `downDepartures_even_layer`,
`filter_or_length_of_disjoint`, `inDir_vertical_of_even_layer`, `outDir_down_iff_on_even`) —
**the `inDir`/`downDepartures` layer the counting law rests on is the part the gate never looked
at**; axiom-free theorems **1**. "`12/12` 全部打印" is false for the file as a whole: the same
error the `def`-is-not-a-theorem rule prevents, committed in prose by the lead.

### 6.4 `[A294]`'s `NoCutBelow` is a **predicate definition**, not "an open obligation"

`research/AUDIT_ROUND27.md` §2/§3.2 lists `A294` as `1 def : Prop`, "an open obligation the
report has not accounted for". The bytes say `[A294]`:177 `def NoCutBelow (M : Nat) (B : Block)
: Prop := ∀ k, 1 ≤ k → k < M → ¬ CutAtM M k B` — a **parameterised predicate**, used in
`[A294]`:267's refutation and `:182`'s equivalence with `[A293]`'s `n10CutVerdict`. It states
nothing, so it cannot be open; the module's docstring says so. Counting it as an obligation is
the mirror image of the `def`-as-theorem error — same token, wrong column (§5.3).

### 6.5 The audit's `CaseI91` row reads `FAIL (EXIT=1)` against a superseded revision

Re-running `scripts/audit_round27.py` (`4440b8c5`) at `03:52` still prints
`CaseI91SeventeenthFamilyClasses … FAIL (EXIT=1)`. **Correct as a gate verdict, misleading as a
description of the file**: the tool joins the module to the only `.summary` present
(`0b34fae7`, 0 prints, 101 errors) while the file is `9a347010` with 60/60 prints, a 5,564 B log
with 0 errors and an 8.3 MB `.olean`. Both are true — *the last gate on this module failed*,
and *the current bytes have never failed a gate because none ran on them*. Class 3 detects the
drift and cannot express it with one status column. Request, not defect: **a `summary_stale`
flag, so "no verdict for these bytes" prints without reading as "failed".**

### 6.6 `[S94]`'s "13 prints / 13 theorems" is true only for **public** theorems

The round-27 record and `[S94]`'s report say 13 theorems, 13 prints. The file at `b87bee3b`
declares **15** (13 public + `private` `rk_lt`, `layer_step`), prints 13, and carries 5
`def : Prop`: **13/13 public, 13/15 all-declaration** — the class-1 shape again, in a module
that passed. Not a trust defect (the helpers are index arithmetic), but the number must carry
its taxonomy.

### 6.7 Two carried corrections not to lose in the merge

**Memory figures are three measurements:** `[S90]`'s docstring 1.22 GB for a 24-word chunk
*alone*, ~1.50 GB for 48 words, OOM at 64; the round-26 log's 1.40 GB is *whole-run peak RSS*;
the import+storage+chunk sum is 1.44 GB — say which, or the number is not reusable.
**`wall=0s` is a harness artifact, not a verdict** (V9-C9): sub-second builds record `0s`, so the
discriminator is `.olean` mtime vs source mtime — the column §0.3 prints.

## 7. What is left, and the dispatch rules that follow

### 7.1 One obligation, five fronts

| front | what is dead | what is left | grade |
| :--- | :--- | :--- | :--- |
| B (seam) | A2 structural comparison (R1), A3 displacement ladder (R2), B3 counting corridor (R3) | **`BotOccupied` ∧ displacement**, equivalently `¬ ResidualGapThree` | `[O]`, one `def : Prop`, no known decomposition |
| B′ (port voltage) | **the tier** (R4) | nothing admissible; a word-level non-count is the only legal re-entry | `[O]` ×2, not restated |
| A (width) | **width-universality** (R5) | the family-relative verdict over `allEightCutFree10` = the ceiling; `checkBlock_union` is real composition | `[K]` + `[KD]`, family-scoped |
| C (rank) | "sharpen the corridor" as a theorem (R7) | `[R91].Rank1UndirectedGate`; the even-separation necessary condition | `[O]` + `[K]` |
| D (family 17) | the failed artifact (0/71) | 71/71 prints, **0 kernel witnesses**; the first `∃` is round 28 | `[K]` + `[E]` |
| B (period) | "the scan will close" (R6) | `P = 24` conditional; the budget curve as a first-class result | `[K]` given `[O]` |

### 7.2 Five dispatch rules, each bought by a row above

1. **Never dispatch on one of §2's names separately**: `BP133`/`BP136`/
   `BP134P.SeventhSuccRankOdd` are one Prop, and `BP130` must be dispatched as
   `staircaseNetX = 0`. (R2, §2)
2. **Never commission a descent on a monotone count** — the answer is free and worthless. (R4)
3. **Never commission a comparison across tiers**: check the tier *before* the lane. (R1)
4. **A route whose positive form is an equivalence to the open problem is a re-encoding**; fund
   it only if it also yields a normal form or a new necessary condition. (R2)
5. **A negative is a deliverable only if it names its successor and its cost law**; "blocked"
   with neither is not a result. (R1 names its successor, R6 its cost law.)

### 7.3 The sentence the appendix licenses

> **Rounds 24–27 retired five routes — two by proving the route is the open problem restated, one
> by proving its object is its own definition, one by refuting a universal from inside its own
> family, one by proving the technique cannot discharge its own hypothesis — leaving one open
> obligation, two evidence-tier statements and one conditional kernel floor.**

## 8. UNVERIFIED register

Nothing below is used as a premise above; each row says what would verify it.

| # | claim | why unverified | what would verify it |
| :-: | :--- | :--- | :--- |
| U1 | `[CI91]`/`[CI91b]` both `EXIT=0` at `-M1536` | no `.summary` for either digest; the only one is `0b34fae7`/`EXIT=1` | one `.summary` per module: `EXIT=0`, `errors=0`, `memcap=0`, current `md5_after`, 60 + 11 rows |
| U2 | `/tmp/un91.lean` passes at `-M8192` in 31 s | file exists (202,426 B), no gate record | one gate run recording `EXIT=`/wall/md5 |
| U3 | `[S93]`/`[S94]`/`[S95]`/`[A294]`/`[B149]`/`[R137]` build clean | complete axiom rows, `.olean` newer, but **no `EXIT=`** (§0.3) | the same six re-gated in the archived format |
| U4 | `P = 24` survivors 6,137 (`k=10`) / 3,019 (`k=11`) / 1,444 (`k=12`) | lane measurements in `[S93]`:24–42; only `k=12` is materialised | re-run `prunePrefix 24 k` and count |
| U5 | 1.22 / ~1.50 / 1.44 / 1.40 GB memory readings | four different measurements (§6.7) | `/usr/bin/time -v` per chunk shape |
| U6 | F8's 3,588 + 1,072 instantiations, 0 vacuous | `[E]` report numbers | `python3 scripts/fam17_classes_round27.py` |
| U7 | the identity/version of the CaDiCaL behind `P64`/`P74` | 16-byte outputs, no banner | a re-run on a solver of recorded version |
| U8 | whether the Daytona box is still provisioned | a directory tree cannot say | a job, or an operator statement |
| U9 | `[S94]`:379's antecedent is uninhabited for `P ≤ 26` | rests on the census | the census, plus a word at `P ≤ 26` (none known) |
| U10 | the `private`-helper gaps in `[S92]`/`[S94]` are benign | unprinted, so their axiom sets are unrecorded | print them inside the declaring file |

## 9. Provenance appendix — full digests, so two same-named artifacts cannot be confused

Measured `03:52`: `md5sum` (32 hex), `stat` mtime, `wc -l`. A `…` row is a prefix of a digest
this lane did not print in full; the 8-hex prefix plus bytes plus mtime is a unique key on this
checkout, and any row completes with `md5sum <path>`.

| key | md5 (full) | bytes | lines | mtime |
| :--- | :--- | ---: | ---: | :--- |
| `[S90]` | `d59b84bfe79d335cf0597abfd8a56373` | 66,537 | 2,810 | 2026-12-10 02:36 |
| `[S91]` | `dc66ace45099dc810525c6b5164552ed` | 11,984 | 250 | 2026-12-10 01:59 |
| `[S92]` | `b9050fb9e5a009256c829c0aa5654321` | 19,640 | 401 | 2026-12-10 02:14 |
| `[S93]` | `99b2c17162edf27136afe32644ef6901` | 51,456 | 2,235 | 2026-12-10 02:57 |
| `[S94]` | `b87bee3b…` | 25,335 | 493 | 2026-12-10 03:04 |
| `[S95]` | `6e2b6452…` | 15,247 | 309 | 2026-12-10 03:05 |
| `[A293]` | `ede5543da9e22899811157a23241bc5d` | 15,697 | 330 | 2026-12-10 01:54 |
| `[A294]` | `1b69dcd94cd3bf7b6be63d125cdf59db` | 16,551 | 344 | 2026-12-10 03:01 |
| `[B144]` | `4b44a911…` | 15,959 | 363 | 2026-12-09 23:17 |
| `[B145]` | `9c0d1c10…` | 9,780 | 200 | 2026-12-09 23:58 |
| `[B146]` | `fa899e50…` | 12,371 | 285 | 2026-12-09 23:56 |
| `[B147]` | `97d1641f446d508546214f6e4c7f7ffb` | 21,097 | 448 | 2026-12-10 01:12 |
| `[B148]` | `713c0a9a9a4371bc9f0846a872353617` | 17,918 | 403 | 2026-12-10 02:00 |
| `[B149]` | `5a54e85c7395fa91d330aeaa227f3158` | 8,714 | 178 | 2026-12-10 02:54 |
| `[R136]` | `f54082e734746f12f5a6934f3b6d5aec` | 16,720 | 346 | 2026-12-10 02:14 |
| `[R137]` | `66452e22880f88e1fc7727c02be25352` | 18,752 | 416 | 2026-12-10 03:04 |
| `[CI91]` | `9a3470105dc5d4962238041cb8bc23b8` | 166,012 | 2,352 | 2026-12-10 03:34 |
| `[CI91b]` | `2ed100ba3fd3069ffbaed543bfbbe66a` | 39,845 | 551 | 2026-12-10 03:29 |

**Reports and scripts cited**, digest (8) / lines / mtime: `research/AUDIT_ROUND27.md`
`51a7e6d9` / 553 / 03:06; `scripts/audit_round27.py` `4440b8c5` / 1,563 / 03:04;
`research/F8_ROUND27.md` `f10125eb` / 572 / 03:02; `scripts/fam17_classes_round27.py`
`4704afbd` / 1,614 / 03:02; `scripts/fam17_cap_bfs2.py` `f160c77e` / — / 01:55;
`research/PREPRINT_V10_DELTA_V9.md` `4822c474` / 569 / 02:59;
`research/ROUND27_DAYTONA_DIGEST.md` `e02b0660` / 104 / 02:59;
`research/daytona-2026-12-08/SUMMARY.md` `1eceb379` / 487 / 2026-12-09 23:01.

**Re-derivation:** coverage by `grep -cE '^#print axioms'` against
`grep -cE '^(private )?(theorem|lemma) '` (never quote one without the other); T4 by
`grep -n ':= rfl' S95…lean`; R4 by `grep -c pvUpTo B148…lean` (= 0); and the audit by
`python3 scripts/audit_round27.py --json`.

**End of ledger.** Rounds ≤ 27 only. No round-28 result appears anywhere above; the sibling
lanes were running when this was written, and this file should be **re-read** when they land.
