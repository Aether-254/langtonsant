/-
Copyright (c) 2026 Langton's Ant Research.  All rights reserved.

# S113 — Layer-table minimal period, self-contained (round 35, lane P3, Front B)

`S107` (`S107LayerTablePeriodMinimal`) proved the two-parameter layer table
`s107_layerTable P c := s100_dirOf (P + 2 * c)` has period 4 in `P` and period
2 in `c`, that the `P`-period is *not* 2 (closed witness `N = 0`), and that the
`c`-period is *not* 1 (closed witness `(P, c) = (0, 0)`).  But the `P`-direction
**period-1 exclusion was only written in the docstring**, never as a kernel
theorem: `s107_period_four_minimal` refutes period 2 but the docstring's
"period 1 is trivially excluded (`dirOf 1 = .east ≠ .north = dirOf 0`)" had no
`∃ N, s100_dirOf (N + 1) ≠ s100_dirOf N` theorem behind it.

This file closes exactly that one gap and collects the scattered S107 facts into
*self-contained* minimality theorems.  It re-derives nothing: only `S107` is
imported (its `.olean` exists), and `s107_dirOf_period_four`,
`s107_period_four_minimal`, `s107_layerTable`, `s107_layerTable_residue`,
`s103_dirOf_mod4`, `s100_dirOf` are reused by import.

## Deliverables (all kernel, all public, one `#print axioms` row each)

1. `s113_period_one_impossible : ∃ N, s100_dirOf (N + 1) ≠ s100_dirOf N` — the
   missing period-1 exclusion, now a kernel theorem with the explicit closed
   witness `N = 0` (`s100_dirOf 1 = .east ≠ .north = s100_dirOf 0`, `decide
   +kernel`, no axioms).
2. `s113_minimal_period_four : (∀ N, s100_dirOf (N + 4) = s100_dirOf N) ∧
   (∃ N, s100_dirOf (N + 2) ≠ s100_dirOf N) ∧ (∃ N, s100_dirOf (N + 1) ≠
   s100_dirOf N)` — the S107 conclusions fused into ONE self-contained
   minimality theorem: period 4 holds, and both proper divisors 1 and 2 are
   excluded by explicit witnesses.
3. `s113_minimal_c_two : (∀ N c, s100_dirOf (N + 2 * (c + 2)) = s100_dirOf
   (N + 2 * c)) ∧ (∃ N c, s100_dirOf (N + 2 * (c + 1)) ≠ s100_dirOf (N + 2 * c))`
   — the `c`-direction period is exactly 2, not 1 (witness `(N, c) = (0, 0)`,
   `south ≠ north`).
4. `s113_layerTable_reduced P c := s107_layerTable (P % 4) (c % 2)` — the residue
   function; `s113_layerTable_residue` (pointwise) and
   `s113_layerTable_residue_function` (the *function-form* strengthening
   `s107_layerTable = s113_layerTable_reduced`) pin the whole 8-row table to the
   pair `(P % 4, c % 2)`, with `s113_layerTable_matrix` fixing all 8 entries by
   one `decide +kernel`.
5. Documentation: these are **arithmetic properties of the heading normal form
   `dirOf`** (i.e. `s100_dirOf`), NOT any ant *trajectory* period theorem — see
   "What this does NOT license" below.

## What this does NOT license

This lane concerns **layer-table arithmetic only**: the heading normal form
`s100_dirOf (P + 2 * c)` and the minimality of its `P`- and `c`-periods.  It is
an elementary mod-4 / mod-2 bookkeeping statement and does **not** talk about,
license, mention, or assume any of:

* the trajectory, drift, or phase conjuncts of `candidateGeom` / `prunePrefix`
  (still *positional*, per `S100.s100_prunePrefix_congr_positional` and `S96`);
* `S87.survivorComplete 24 12 survivors24` (OPEN);
* the no-consistent-word theorem `s93_no_consistent_word_24` (OPEN);
* `HighwayConjecture` / `Period104Conjecture` (OPEN);
* any claim that an ant *trajectory* has period 4 or 2, or enters a highway.

In particular "`s100_dirOf` has minimal period 4" is a statement about the
4-element direction group, NOT about any ant run.  It says nothing about the
positions `(run s n).pos` or their recurrence.

## Trust base

Pure Lean 4 kernel: no `sorry`, no `admit`, no custom `axiom`, no `opaque`,
no `native_decide`, no `Lean.ofReduceBool`, no `unsafe`, no `implemented_by`,
no `private theorem`, no `def ... : Prop`.  Closed-numeral facts use
`decide +kernel`; arithmetic is `omega` (a decision procedure, not an axiom).
Every public theorem's axiom set is ⊆ {propext, Quot.sound}; the closed-numeral
`decide +kernel` theorems carry no axioms at all.  No `Classical.choice` is
introduced anywhere (the witnesses are the closed numerals `0` and `(0, 0)`).
-/

import S107LayerTablePeriodMinimal

namespace LangtonsAnt.S113

open LangtonsAnt
open LangtonsAnt.S100
open LangtonsAnt.S103
open LangtonsAnt.S107

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! ## 0. Closed-numeral direction witnesses -/

/-- The four basic residues of the heading normal form, each direction computed
by the kernel: `s100_dirOf 0 = .north`, `s100_dirOf 1 = .east`,
`s100_dirOf 2 = .south`, `s100_dirOf 3 = .west`.  These are the closed numerals
behind every `∃`-witness in this file. -/
theorem s113_dirOf_evals :
    s100_dirOf 0 = .north ∧ s100_dirOf 1 = .east ∧
    s100_dirOf 2 = .south ∧ s100_dirOf 3 = .west := by
  decide +kernel

/-! ## 1. Period 1 is impossible (deliverable 1) -/

/-- **Period 1 is excluded.**  The explicit closed witness `N = 0`:
`s100_dirOf (0 + 1) = s100_dirOf 1 = .east ≠ .north = s100_dirOf 0`.  This is
the period-1 exclusion that `S107.s107_period_four_minimal` only stated in its
docstring; here it is a kernel theorem (no axioms). -/
theorem s113_period_one_impossible : ∃ N, s100_dirOf (N + 1) ≠ s100_dirOf N := by
  refine ⟨0, ?_⟩
  decide +kernel

/-! ## 2. Minimal period 4, self-contained (deliverable 2) -/

/-- **Minimal period of `s100_dirOf` is 4.**  All three conjuncts in ONE theorem:
period 4 holds (`s107_dirOf_period_four`), period 2 is excluded
(`s107_period_four_minimal`, witness `N = 0`), and period 1 is excluded
(`s113_period_one_impossible`, witness `N = 0`).  Since the only proper divisors
of 4 are 1 and 2, the period is exactly 4. -/
theorem s113_minimal_period_four :
    (∀ N, s100_dirOf (N + 4) = s100_dirOf N) ∧
    (∃ N, s100_dirOf (N + 2) ≠ s100_dirOf N) ∧
    (∃ N, s100_dirOf (N + 1) ≠ s100_dirOf N) := by
  exact ⟨s107_dirOf_period_four, s107_period_four_minimal, s113_period_one_impossible⟩

/-! ## 3. The c-direction period is exactly 2 (deliverable 3) -/

/-- **The `c`-direction period is exactly 2, not 1.**  First conjunct: shifting
`c` by 2 adds `2 * 2 = 4` to the right-turn count, so by the 4-periodicity
`s100_dirOf (N + 2 * (c + 2)) = s100_dirOf (N + 2 * c)`.  Second conjunct: the
explicit closed witness `(N, c) = (0, 0)` gives
`s100_dirOf (0 + 2 * 1) = s100_dirOf 2 = .south ≠ .north = s100_dirOf (0 + 2 * 0)`,
so `2·c` is *not* inert and the period is genuinely 2. -/
theorem s113_minimal_c_two :
    (∀ N c, s100_dirOf (N + 2 * (c + 2)) = s100_dirOf (N + 2 * c)) ∧
    (∃ N c, s100_dirOf (N + 2 * (c + 1)) ≠ s100_dirOf (N + 2 * c)) := by
  constructor
  · intro N c
    have h : N + 2 * (c + 2) = (N + 2 * c) + 4 := by omega
    rw [h]
    exact s107_dirOf_period_four (N + 2 * c)
  · refine ⟨0, 0, ?_⟩
    decide +kernel

/-! ## 4. Residue structure of the layer table (deliverable 4) -/

/-- **The residue function.**  The layer table compressed to the pair of residues
`(P % 4, c % 2)`.  This is the *function form* requested: a plain `Nat → Nat →
Direction` function whose value depends only on `(P % 4, c % 2)` by construction. -/
def s113_layerTable_reduced (P c : Nat) : Direction := s107_layerTable (P % 4) (c % 2)

/-- **Residue reduction, pointwise.**  The full layer table equals the residue
function at every point (the S107 residue fact, re-referenced). -/
theorem s113_layerTable_residue (P c : Nat) :
    s107_layerTable P c = s113_layerTable_reduced P c := by
  unfold s113_layerTable_reduced
  exact s107_layerTable_residue P c

/-- **Residue reduction, function form.**  As functions, `s107_layerTable` IS the
residue function `s113_layerTable_reduced` — the strengthening of the pointwise
S107 residue fact to an equality of functions. -/
theorem s113_layerTable_residue_function :
    s107_layerTable = s113_layerTable_reduced := by
  funext P c
  exact s113_layerTable_residue P c

/-- **The complete 8-entry table** through the residue function (rows
`P mod 4 ∈ {0,1,2,3}`, columns `c mod 2 ∈ {0,1}`), fixed by one `decide +kernel`.
Together with `s113_layerTable_residue_function` this is the *complete*
two-parameter table: exactly 8 entries, pinned by their representatives. -/
theorem s113_layerTable_matrix :
    [s113_layerTable_reduced 0 0, s113_layerTable_reduced 0 1,
     s113_layerTable_reduced 1 0, s113_layerTable_reduced 1 1,
     s113_layerTable_reduced 2 0, s113_layerTable_reduced 2 1,
     s113_layerTable_reduced 3 0, s113_layerTable_reduced 3 1]
    = [.north, .south, .east, .west, .south, .north, .west, .east] := by
  decide +kernel

/-! ## 5. What this does NOT license -/

/- **Scope marker (documentation, not a theorem).**  `s100_dirOf` is the heading
normal form `n ↦ (.right)^n .north`, and everything above is a mod-4 / mod-2
arithmetic statement about it.  It is **not** an ant-trajectory period theorem:
nothing here asserts that `(run s n).pos`, `(run s n).dir`, or any ant run is
periodic, nor that a highway is entered.  See the header "What this does NOT
license" for the explicit list of unlicensed claims. -/

end LangtonsAnt.S113

/-! ## Axiom audit (printed/total = 7/7) -/

set_option format.width 200

#print axioms LangtonsAnt.S113.s113_dirOf_evals
#print axioms LangtonsAnt.S113.s113_period_one_impossible
#print axioms LangtonsAnt.S113.s113_minimal_period_four
#print axioms LangtonsAnt.S113.s113_minimal_c_two
#print axioms LangtonsAnt.S113.s113_layerTable_residue
#print axioms LangtonsAnt.S113.s113_layerTable_residue_function
#print axioms LangtonsAnt.S113.s113_layerTable_matrix
