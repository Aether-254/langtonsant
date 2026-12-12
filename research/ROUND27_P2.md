# ROUND 27 — Lane P2 — Front B seam / displacement monotonicity

**File:** `scratch-codex/persist-b/S94SeamDisplacementMonotone.lean`
**Report:** `research/ROUND27_P2.md`

## 1. Gate (the only acceptance test)

```
cd /root/langtonsant/scratch-codex/persist-b
export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d"
/usr/local/bin/lean -M1536 -DwarningAsError=true -o S94SeamDisplacementMonotone.olean S94SeamDisplacementMonotone.lean
```

| quantity | value |
| :-- | :-- |
| md5 before | `b87bee3b54cca170d6edc49aeb203671` |
| md5 after | `b87bee3b54cca170d6edc49aeb203671` (equal ✓) |
| lines | 493 |
| wall time | ~1.0 s (1043 ms) |
| EXIT | 0 |
| error lines | 0 |
| `#print axioms` printed | 13 |
| `#print axioms` total | 13 (all theorems audited) |
| `sorry` / `axiom` / `native_decide` / `Lean.ofReduceBool` / `opaque` / `unsafe` / `implemented_by` | **none** (the only hits are the docstring's "ZERO …" disclaimer) |

## 2. What was done

(a) **Displacement formalised in the campaign's vocabulary** as two definitions:

* `staircaseDisplacement P w u e : Point := wordPos w e − wordPos w u` — the
  quantity `BP130:40–60` describes (`wordPos e = wordPos u + (0,−1)`);
* `staircaseNetX P w u e : Int := (wordPos w e).1 − (wordPos w u).1` — the
  single scalar behind it (re-exposing `BP134C.bottomSheetScalar`).

(b) **Kernel laws for the displacement** (all proved):

* `s94_displacement_additive` — displacement is additive over run segments;
* `s94_run_displacement_class` — `wordPos(npk u n)` is `Drift.SameClass` of the
  local unrolled walk, i.e. the displacement is **bounded by the drift**
  `diagDrift m = (m,−m)`;
* `s94_run_layer_telescopes` — layer change telescopes into ±1 `layerDelta`
  steps (monotone/additive in the layer coordinate);
* `s94_staircase_transverse_to_drift` — `layer u = B+3`, `layer e = B+2`, so
  the net displacement has layer −1 and is **never** a multiple of the drift:
  `(0,−1)` is the *minimal transversal*, not a drift-class statement;
* `s94_bottomSheetDisplacement_iff_netX_zero` —
  `BP130.BottomSheetDisplacement ⟺ staircaseNetX = 0`.

(c) **The reduction ladder** (kernel, over the three lanes' own named `def`s):

* `s94_ordering_inputs_equivalent` + `s94_whiteS0SeventhSucc_iff_staircaseSingleRiser`
  — `SeventhSuccRankOdd (BP134P)`, `StaircaseSingleRiser (BP136)` and
  `WhiteS0SeventhSuccIsLowerGate (BP133)` are **all the same fact `s₅ = e`**;
* `s94_seam_implies_rank_odd` — the counting lane's
  `seam_single_nonwrapping_run (BP138)` **implies** `SeventhSuccRankOdd`; the
  converse is open, so the seam input is **strictly stronger**;
* `s94_blackV_obligation_iff_not_residual` (★) — the campaign's single
  obligation `ResidualGapThree → ¬ Branch3B6BlackVCase` is **equivalent to the
  headline `¬ ResidualGapThree`** (via
  `BP129.gap_three_forces_branch3B6_surviving_subcase`);
* `s94_blackV_false_of_three_inputs` (★) — the assembled kill: in the full
  black-`v` corridor, `BottomSheetDisplacement ∧ LaneTwoFold ∧ RunReachesGate`
  makes `Branch3B6BlackVCase` impossible (engine:
  `BP132.branch3B_span6_white_C0_v_black_false`).

(d) **`ResidualGapThree` is NOT known inhabited.** The exhaustive word census
finds no `ConsistentWord` for any `P ≤ 26` (`BP143` / `CAMPAIGN_STATE`), and no
shipped word satisfies the residual. Every residual-conditioned statement here
is therefore a statement about the *clause*, not about a word. The witness
`stdHighwaySE` (`P = 104`, `m = 2`) certifies the word class and the
`¬ ResidualGapThree` branch, **not** the `m ≥ 3` residual corridor.

## 3. Named obligations (counted separately — `def X : Prop`, NOT theorems)

| `def` | content | inhabitation status |
| :-- | :-- | :-- |
| `LaneTwoFold m P w u e` | = BP132's `hno_mid`: `u`'s drift class is exactly `{u, nextPhase e}` | open (substantive census) |
| `RunReachesGate P w v e` | `∃ d < P, nextPhaseᵈ(nextPhase v) = e` (the run reaches `e`) | open (run-length law, S89's missing input) |
| `RunMonotone m P w a d` | `Drift.stableTime` is monotone along the run | **inhabited** at `d = 0` (`s94_runMonotone_zero`) |
| `BottomSheetKillInput m P w u v e` | conjunction of the three above | open |
| `BlackVKill` | ∀-quantified `hnoBlackV` obligation | pointwise `⟺ ¬ ResidualGapThree` (open as a fact; its pointwise clause is attained by `stdHighwaySE`) |

Non-`Prop` definitions (not obligations): `staircaseDisplacement : Point`,
`staircaseNetX : Int`.

## 4. Per-theorem axiom table (mechanically printed)

Axioms are a subset of `{propext, Classical.choice, Quot.sound}` for every theorem.

| theorem | axioms |
| :-- | :-- |
| `s94_displacement_additive` | propext, Quot.sound |
| `s94_run_displacement_class` | propext, Quot.sound |
| `s94_run_layer_telescopes` | propext, Quot.sound |
| `s94_staircase_transverse_to_drift` | propext, Quot.sound |
| `s94_bottomSheetDisplacement_iff_netX_zero` | propext, Quot.sound |
| `s94_ordering_inputs_equivalent` | propext, Classical.choice, Quot.sound |
| `s94_whiteS0SeventhSucc_iff_staircaseSingleRiser` | **none** |
| `s94_seam_implies_rank_odd` | propext, Classical.choice, Quot.sound |
| `s94_blackV_obligation_iff_not_residual` | propext, Classical.choice, Quot.sound |
| `s94_blackV_false_of_three_inputs` | propext, Classical.choice, Quot.sound |
| `s94_runMonotone_zero` | propext, Quot.sound |
| `s94_stdHighway_witness` | propext, Classical.choice, Quot.sound |
| `s94_arithmetic_witnesses` | **none** |

## 5. Unconditional vs conditional split

* **8 unconditional** theorems: `s94_displacement_additive`,
  `s94_run_displacement_class`, `s94_run_layer_telescopes`,
  `s94_staircase_transverse_to_drift`,
  `s94_bottomSheetDisplacement_iff_netX_zero`,
  `s94_whiteS0SeventhSucc_iff_staircaseSingleRiser`, `s94_runMonotone_zero`,
  `s94_arithmetic_witnesses` — universal displacement/arithmetic laws, no
  word-level hypotheses.
* **5 conditional** theorems: `s94_ordering_inputs_equivalent`,
  `s94_seam_implies_rank_odd`, `s94_blackV_obligation_iff_not_residual`,
  `s94_blackV_false_of_three_inputs`, `s94_stdHighway_witness` — conditional on
  the standard `ConsistentWord`/drift/corridor hypotheses. None of them
  *assumes* `ResidualGapThree`; the residual appears only as an implication
  antecedent (schema-compliant).

## 6. Non-vacuity witnesses

* `s94_stdHighway_witness` — the standard `P = 104`, `m = 2` highway is a real
  `ConsistentWord` with exact drift, `¬ ResidualGapThree`, and
  `¬ Branch3B6BlackVCase` (witnesses the word class and the non-residual branch).
* `s94_runMonotone_zero` — `RunMonotone m P w a 0` is inhabited (run length 0).
* `s94_arithmetic_witnesses` — the displacement/layer/threshold numerals.

## 7. What is strictly stronger / weaker (the honest ladder)

* `SeventhSuccRankOdd`, `StaircaseSingleRiser`, `WhiteS0SeventhSuccIsLowerGate`
  are **equivalent** (all `s₅ = e`).
* `seam_single_nonwrapping_run` is **strictly stronger** than
  `SeventhSuccRankOdd` (implication proved; converse open).
* `BP130.BottomSheetDisplacement` is the **geometric** form of the same single
  fact (`wordPos e = wordPos u + (0,−1)` ⟺ `staircaseNetX = 0`); it is not a
  drift-class statement (it is transverse to `diagDrift m`).
* The black-`v` kill is **exactly** `BottomSheetDisplacement ∧ LaneTwoFold ∧
  RunReachesGate` (`s94_blackV_false_of_three_inputs`) — i.e. displacement +
  a two-fold lane census + the run reaching the gate. `S42.BotOccupied` (S92's
  counting input) is a *separate, weaker* bottom-layer saturation statement; it
  pins the seam `S→W` count to `m` but does not by itself pin the run length or
  the lane-freshness.

## 8. Quotable sentence

> The entire Front-B gap-three residual reduces to the single named implication
> `ResidualGapThree → ¬ Branch3B6BlackVCase`, which is kernel-equivalent to
> `¬ ResidualGapThree`; its only remaining discharge is the conjunction
> `BottomSheetDisplacement ∧ LaneTwoFold ∧ RunReachesGate` — displacement, a
> two-fold lane census, and the run reaching the lower gate — and the
> residual's antecedent is not known inhabited (no consistent word for `P ≤ 26`).
