# ROUND26 P2 — S91SeamFluxContradiction (Front B, Best-of-N route A2)

## Deliverable

- **Path:** `scratch-codex/persist-b/S91SeamFluxContradiction.lean`
- **Lines:** 250
- **md5 (source):** `dc66ace45099dc810525c6b5164552ed`
- **md5 stable across compile:** yes (before `dc66ace45099dc810525c6b5164552ed` = after `dc66ace45099dc810525c6b5164552ed`)
- **EXIT:** `0`; wall ≈ 0.9 s (warm), no errors, no warnings (`-DwarningAsError=true`), no `-M1536` cap hit.

## Verdict

**The commissioned structural route — "derive a quantitative identity from the
seam, then contradict B145's even-midpoint layer balance" — is DEAD.**  The
precise reason, stated as a theorem rather than as prose: B145's layer balance
is a *census* quantity, and the residual census already pins it with **no
reference to the seam**.

`EvenMidpointLayerBalance m P w := (leftCount .east = leftCount .north + m/2)`.
Both inputs are fixed by `BP129.gap_three_forces_branch3B6_surviving_subcase`
as `lE = 2`, `lN = 1`.  Hence under `ResidualGapThree` the layer balance is
*exactly* the single arithmetic condition `m/2 = 1` (i.e. `m ∈ {2,3}`),
independent of the seam.  The seam is an *ordering* predicate (which phases sit
on layer `B+1` before `s₆`); it quantifies over phase membership, not over
global counts, so it cannot alter a comparison already settled by the census.
The two invariants live in different tiers and cannot collide.  **Route marked
dead**, not left as a vague partial.

## What IS proved (5 theorems, all kernel-checked)

| # | theorem | content |
| :-: | :--- | :--- |
| 1 | `s91_residual_even_midpoint_iff_m_le_three` | `ResidualGapThree` ⇒ `EvenMidpointLayerBalance m P w ↔ m/2 = 1` (census route) |
| 2 | `s91_residual_layer_balance_via_b145` | same verdict, derived **through** `B145.b145_layer_balance_iff_arc_count_consistent` + `northCount = k + 3` + `lN = 1` |
| 3 | `s91_residual_not_even_midpoint` | `ResidualGapThree` + `4 ≤ m` ⇒ `¬ EvenMidpointLayerBalance m P w` (off-midpoint) |
| 4 | `s91_m_le_three_arith_nonvacuous` | `m = 3` on-midpoint (`3/2 = 1`), `m = 4` off-midpoint (`4/2 ≠ 1`) — the split is inhabited |
| 5 | `s91_layer_balance_predicate_nonvacuous` | `stdHighwaySE` is a real `ConsistentWord` with the balance **holding** at `m = 0` and **failing** at `m = 2` — the predicate is two-valued |

Theorems 1–3 are the *positive* layer-balance verdict that survives the dead
route: a span-6 residual word, if one exists, is provably on-midpoint for
`m = 3` and off-midpoint for `m ≥ 4`.  This is a new, reusable census consequence
(no existing module states `ResidualGapThree ⇒ (layer balance ⟺ m/2 = 1)`).

## Axiom audit (printed/total = 6/6)

Every declaration has a `#print axioms` line (5 theorems + 1 open `def`).

| declaration | axioms |
| :--- | :--- |
| `s91_residual_even_midpoint_iff_m_le_three` | `{propext, Classical.choice, Quot.sound}` |
| `s91_residual_layer_balance_via_b145` | `{propext, Classical.choice, Quot.sound}` |
| `s91_residual_not_even_midpoint` | `{propext, Classical.choice, Quot.sound}` |
| `s91_m_le_three_arith_nonvacuous` | **none** (axiom-free) |
| `s91_layer_balance_predicate_nonvacuous` | `{propext, Classical.choice, Quot.sound}` |
| `s91_residual_word_open` (def) | none |

Axiom set ⊆ `{propext, Classical.choice, Quot.sound}`.  No `sorryAx`, no
`native_decide`, no `Lean.ofReduceBool`, no `implemented_by`, no `unsafe`, no
`opaque`, no `axiom`.  `decide` appears only on closed numerals.

**Axiom-free content: 1 theorem** (`s91_m_le_three_arith_nonvacuous`, pure
`decide`).  The open `def` is axiom-free but is an open obligation, not content.

## Non-vacuity

- **Arithmetic split** (`s91_m_le_three_arith_nonvacuous`): both `m/2 = 1`
  (`m = 3`) and `m/2 ≠ 1` with `m ≥ 4` (`m = 4`) are witnessed by closed
  numerals, so the `↔` in theorems 1–2 is a genuine two-way condition.
- **Predicate two-valuedness** (`s91_layer_balance_predicate_nonvacuous`): the
  standard 104-step highway is a real `ConsistentWord` attaining both truth
  values of `EvenMidpointLayerBalance`.
- **Honest caveat**: theorems 1–3 are conditioned on `ResidualGapThree`, and no
  span-6 residual word is known to exist.  The residual-conditioned negative
  `¬ EvenMidpointLayerBalance` (theorem 3) is therefore **conditionally
  non-vacuous**: it is a real deduction from the census, but its antecedent's
  inhabitability is the campaign's open question.

## Open items & the precise missing input

1. `s91_residual_word_open` (`def … : Prop`) — existence of a span-6 residual
   word, `3 ≤ m`.  OPEN; this file neither proves nor refutes it.
2. The seam's true missing input (unchanged from `S89`): the bottom-sheet run
   length / staircase displacement `Nat.repeat (nextPhase P) d s₀ = e` together
   with `wordPos w e = wordPos w u + (0,-1)` (`BP130.BottomSheetDisplacement`),
   plus stable-time monotonicity of that run.  This is the *geometric/ordering*
   input a structural contradiction would need.

**Why B145 cannot be that input:** B145's layer balance is discharged *by the
census alone* (theorem 1), so it contributes no new geometric information — it
cannot distinguish a seam-satisfying word from a seam-violating word.  Any
`seam → False` must come from a geometric/ordering invariant (the run length),
not from a global count.

## Gate line

```
GATE: EXIT=0 prints=6/6 axiomfree=1 open=1
```
