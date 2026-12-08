import A219Extract

/-!
# Round 221 -- unconditional quadratic bounds for `eta` and the class multiplicity

Round 219's `rankEta_cumulative_gap` says that inside one translation class of a
consistent drift-`(2,-2)` word, `eta` grows by at least `8` per rank.  That turns
a *window* bound on `eta` into a *rank index* (class multiplicity) bound.  Round
219 left the window bound as a hypothesis (`rankEta_window_bound`).  This module
discharges it unconditionally, using only the geometry of `wordPos`:

`(wordPos w n).1` is the `x`-coordinate after `n` single steps from the origin,
so `|(wordPos w n).1| <= n`.  For a phase `i < P`,

  `eta P w i = 2 * i - P * (wordPos w i).1`,

hence the purely arithmetic bounds

  `-(P * P) <= eta P w i <= P * P + 2 * P`.

Combining these at rank `k` and at rank `0` with the round-219 gap gives

  `8 * k <= 2 * (P * P) + 2 * P`     (`rankEta_quad_window`),

and taking `k = classMult - 1` yields the unconditional class-multiplicity bound

  `4 * classMult <= P * P + P + 4`   (`classMult_quad_bound`).

Everything is checked by the Lean kernel: no `sorry`, no `axiom`, no
`native_decide`, no Mathlib.  The only arithmetic tool beyond the kernel
reduction is `omega` plus `Int.mul_le_mul_of_nonneg_left`.
-/

namespace A221

open LangtonsAnt
open LangtonsAnt.WidthLemmas
open LangtonsAnt.TwoCellDiagonal

/-! ## 1. The `x`-coordinate window of an actual word prefix -/

/-- After `n` steps the `x`-coordinate is still inside `[-n, n]`.  This is the
`fst` half of `LangtonsAnt.wordPos_bounds`, exposed under its own name for the
`eta` estimate. -/
theorem wordPos_fst_bounds (w : Nat → Bool) (n : Nat) :
    -(n : Int) ≤ (wordPos w n).1 ∧ (wordPos w n).1 ≤ (n : Int) := by
  have h := wordPos_bounds w n
  exact ⟨h.1, h.2.1⟩

/-! ## 2. Unconditional quadratic bounds on `eta` -/

/-- For every phase `i < P` the common time coordinate `eta` lies in the
quadratic window `[-P*P, P*P + 2*P]`.  No consistency, drift, or parity
hypothesis is used: this is plain word geometry. -/
theorem eta_quad_bounds {P i : Nat} (w : Nat → Bool) (hi : i < P) :
    -((P : Int) * (P : Int)) ≤ eta P w i ∧
      eta P w i ≤ (P : Int) * (P : Int) + 2 * (P : Int) := by
  have hb := wordPos_fst_bounds w i
  have hPi : (i : Int) ≤ (P : Int) := by
    exact_mod_cast Nat.le_of_lt hi
  have hP : (0 : Int) ≤ (P : Int) := by omega
  -- `x >= -i` multiplied by `P >= 0`
  have hxlo : -((P : Int) * (i : Int)) ≤ (P : Int) * (wordPos w i).1 := by
    have h := Int.mul_le_mul_of_nonneg_left hb.1 hP
    rwa [Int.mul_neg] at h
  -- `x <= i` multiplied by `P >= 0`
  have hxhi : (P : Int) * (wordPos w i).1 ≤ (P : Int) * (i : Int) :=
    Int.mul_le_mul_of_nonneg_left hb.2 hP
  -- `i <= P` multiplied by `P >= 0`
  have hii : (P : Int) * (i : Int) ≤ (P : Int) * (P : Int) :=
    Int.mul_le_mul_of_nonneg_left hPi hP
  have hi2 : 2 * (i : Int) ≤ 2 * (P : Int) := by omega
  have hi0 : (0 : Int) ≤ 2 * (i : Int) := by omega
  constructor
  · unfold eta
    omega
  · unfold eta
    omega

/-- The `eta` value at a rank of an actual class, with the phase bound supplied
from the class enumeration. -/
theorem rankEta_quad_bounds {P : Nat} {w : Nat → Bool}
    (hd : wordDrift P w = (2, -2)) (t : Int) (r : Bool) (k : Nat)
    (hk : k < classMult P w t r) :
    -((P : Int) * (P : Int)) ≤ rankEta P w t r k ∧
      rankEta P w t r k ≤ (P : Int) * (P : Int) + 2 * (P : Int) := by
  have hmem : rankPhase P w t r k ∈ Drift.classPhases (2, -2) P w (classRep t r) :=
    DiagonalMultipleLanes.classPhaseAtRank_mem (v := (2, -2)) (c := classRep t r) hd
      drift_two_negTwo_ne_zero hk
  have hkP : rankPhase P w t r k < P := (Drift.mem_classPhases.mp hmem).1
  have hb := eta_quad_bounds w hkP
  exact ⟨hb.1, hb.2⟩

/-! ## 3. The unconditional finite-window rank bound -/

/-- Within one translation class of a consistent drift-`(2,-2)` word, the rank
index obeys `8 * k <= 2 * P * P + 2 * P`.  This removes the window hypothesis
from `A219.rankEta_window_bound`: the window is now the unconditional quadratic
`eta` range of Section 2. -/
theorem rankEta_quad_window {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2))
    (t : Int) (r : Bool) (k : Nat) (hk : k < classMult P w t r) :
    8 * (k : Int) ≤ 2 * ((P : Int) * (P : Int)) + 2 * (P : Int) := by
  have hcum : 8 * (k : Int) ≤ rankEta P w t r k - rankEta P w t r 0 :=
    A219.rankEta_cumulative_gap h hd t r k hk
  have hk0 : 0 < classMult P w t r := by omega
  have htop : rankEta P w t r k ≤ (P : Int) * (P : Int) + 2 * (P : Int) :=
    (rankEta_quad_bounds hd t r k hk).2
  have hbot : -((P : Int) * (P : Int)) ≤ rankEta P w t r 0 :=
    (rankEta_quad_bounds hd t r 0 hk0).1
  omega

/-- Corollary: the per-class multiplicity of a consistent drift-`(2,-2)` word is
at most `(P * P + P) / 4 + 1`, stated division-free as
`4 * classMult <= P * P + P + 4`.  The bound is unconditional (empty classes
included). -/
theorem classMult_quad_bound {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2))
    (t : Int) (r : Bool) :
    4 * (classMult P w t r : Int) ≤
      (P : Int) * (P : Int) + (P : Int) + 4 := by
  by_cases hm : classMult P w t r = 0
  · have hP : (0 : Int) ≤ (P : Int) := by omega
    have hPP : (0 : Int) ≤ (P : Int) * (P : Int) := Int.mul_nonneg hP hP
    rw [hm]
    omega
  · have hpos : 0 < classMult P w t r := by omega
    have hk : classMult P w t r - 1 < classMult P w t r := by omega
    have hb := rankEta_quad_window h hd t r (classMult P w t r - 1) hk
    have hcast : ((classMult P w t r - 1 : Nat) : Int) =
        (classMult P w t r : Int) - 1 := by omega
    omega

/-- The same corollary in the "last rank" form, which is the literal statement
"the top rank index is bounded by the window/8": for nonempty classes,
`8 * (classMult - 1) <= 2 * P * P + 2 * P`. -/
theorem classMult_quad_window {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2, -2))
    (t : Int) (r : Bool) (hm : 0 < classMult P w t r) :
    8 * ((classMult P w t r : Int) - 1) ≤
      2 * ((P : Int) * (P : Int)) + 2 * (P : Int) := by
  have hk : classMult P w t r - 1 < classMult P w t r := by omega
  have hb := rankEta_quad_window h hd t r (classMult P w t r - 1) hk
  have hcast : ((classMult P w t r - 1 : Nat) : Int) =
      (classMult P w t r : Int) - 1 := by omega
  omega

end A221

#print axioms A221.wordPos_fst_bounds
#print axioms A221.eta_quad_bounds
#print axioms A221.rankEta_quad_bounds
#print axioms A221.rankEta_quad_window
#print axioms A221.classMult_quad_bound
#print axioms A221.classMult_quad_window
