/-
  A221SpinSym: kernelized column-spin symmetry  (sigma = 0  <->  sigma = 1).

  Round 219 (A219Parity) formalised the two starting parity states of an even
  closed block by two hand-written matching predicates:

      MatchAt        M B  :  sigma = 0,   ones_i  = M +/- sgn_j
      MatchAtShift   M B  :  sigma = 1,   ones_i  = M -/+ sgn_j

  and proved `parity_dichotomy` by unfolding both sets of equations.

  This module replaces that hand-written correspondence by the *column spin*
  operator on even-length rows,

      spin ⟨ev, od⟩ = ⟨od, rotateRight ev⟩,

  and proves, in the pure kernel, that `spin` is the sigma = 0 <-> sigma = 1
  symmetry of the closed-block system:

    1. `ones_spin`        -- spin preserves the number of black cells,
    2. `sgn_spin`         -- spin negates the signed parity imbalance,
    3. `Width_spin_iff`   -- spin preserves the half-width M,
    4. `spin_matchAt_iff_matchAtShift`
                          -- MatchAt(spin B) <-> MatchAtShift(B): the two parity
                             states are literally the same condition on the spun
                             block.  (This is the pure-kernel upgrade of the
                             numerical rotation identity (R).)
    5. `parity_dichotomy_spin` / `parity_dichotomy_spin_defect`
                          -- a block matched at sigma = 0 and whose spin is
                             matched at sigma = 0 (equivalently, matched at
                             sigma = 1) has every signed imbalance zero and
                             flow defect (0,0); hence a nonzero-defect block is
                             admissible in at most one, and therefore in a
                             uniquely determined, parity state
                             (`nonzero_defect_not_spin_matched`).

  Pure Lean 4 kernel only: no `sorry`, no `axiom`, no `native_decide`, no
  Mathlib (only Std, via A219Parity).
-/

import A219Parity

namespace A221

open A219

/-! ### 1. `rotateRight` and its counting invariants -/

/-- Rotate a list one step to the right: the last element moves to the front.
Implemented via reversal so the counting lemmas below are structural. -/
def rotateRight : List Bool → List Bool
  | l => match l.reverse with
    | [] => []
    | b :: t => b :: t.reverse

/-- Reversing preserves the black count. -/
theorem cnt_reverse : ∀ l : List Bool, cnt (l.reverse) = cnt l
  | [] => rfl
  | b :: t => by
      have ih := cnt_reverse t
      rw [List.reverse_cons, cnt_append, ih]
      cases b <;> simp only [cnt] <;> omega

/-- Rotating right preserves the black count. -/
theorem cnt_rotateRight (l : List Bool) : cnt (rotateRight l) = cnt l := by
  rw [rotateRight]
  cases h : l.reverse with
  | nil =>
      have hl : l = [] := (List.reverse_eq_nil_iff).mp h
      subst l; rfl
  | cons b t =>
      have hl : l = t.reverse ++ [b] := by
        have h2 : l.reverse.reverse = (b :: t).reverse := by rw [h]
        rw [List.reverse_reverse] at h2
        rw [h2, List.reverse_cons]
      rw [hl]
      rw [cnt_append]
      simp only [cnt]
      cases b <;> omega

/-- Rotating right preserves the length. -/
theorem length_rotateRight (l : List Bool) : (rotateRight l).length = l.length := by
  rw [rotateRight]
  cases h : l.reverse with
  | nil =>
      have hl : l = [] := (List.reverse_eq_nil_iff).mp h
      subst l; rfl
  | cons b t =>
      have hl : l = t.reverse ++ [b] := by
        have h2 : l.reverse.reverse = (b :: t).reverse := by rw [h]
        rw [List.reverse_reverse] at h2
        rw [h2, List.reverse_cons]
      rw [hl]
      change (b :: t.reverse).length = (t.reverse ++ [b]).length
      rw [List.length_cons, List.length_append, List.length_reverse, List.length_singleton]

/-! ### 2. Column spin on even-length rows -/

/-- Column spin: swap the even/odd parity classes and rotate the (old) even
half one step right.  This is the sigma = 0 <-> sigma = 1 symmetry. -/
def spin (r : Row) : Row := ⟨r.od, rotateRight r.ev⟩

/-- Spin preserves the number of black cells. -/
theorem ones_spin (r : Row) : (spin r).ones = r.ones := by
  simp only [spin, Row.ones, cnt_rotateRight]
  omega

/-- Spin negates the signed parity imbalance. -/
theorem sgn_spin (r : Row) : (spin r).sgn = -r.sgn := by
  simp only [spin, Row.sgn, cnt_rotateRight]
  omega

/-- Spin preserves the half-width. -/
theorem Width_spin_iff (M : Int) (r : Row) : Width M (spin r) ↔ Width M r := by
  unfold Width spin
  simp only [length_rotateRight]
  exact and_comm

/-! ### 3. `spin` transports `MatchAt` (sigma = 0) to `MatchAtShift` (sigma = 1) -/

/-- The matching condition at sigma = 0 for the spun block is exactly the
matching condition at sigma = 1 for the original block. -/
theorem spin_matchAt_iff_matchAtShift (M : Int) (B0 B1 B2 B3 : Row) :
    MatchAt M (spin B0) (spin B1) (spin B2) (spin B3) ↔ MatchAtShift M B0 B1 B2 B3 := by
  unfold MatchAt MatchAtShift
  simp [ones_spin, sgn_spin, Width_spin_iff, Int.sub_eq_add_neg, Int.neg_neg]

/-- The converse transport: sigma = 1 for the spun block is sigma = 0 for the
original block. -/
theorem spin_matchAtShift_iff_matchAt (M : Int) (B0 B1 B2 B3 : Row) :
    MatchAtShift M (spin B0) (spin B1) (spin B2) (spin B3) ↔ MatchAt M B0 B1 B2 B3 := by
  unfold MatchAt MatchAtShift
  simp [ones_spin, sgn_spin, Width_spin_iff, Int.sub_eq_add_neg, Int.neg_neg]

/-! ### 4. Upgraded parity dichotomy -/

/-- A block matched in both parity states (expressed by spin) has every signed
imbalance zero and every row exactly `M` black cells. -/
theorem parity_dichotomy_spin (M : Int) (B0 B1 B2 B3 : Row)
    (h : MatchAt M B0 B1 B2 B3)
    (hspin : MatchAt M (spin B0) (spin B1) (spin B2) (spin B3)) :
    B0.sgn = 0 ∧ B1.sgn = 0 ∧ B2.sgn = 0 ∧ B3.sgn = 0 ∧
    B0.ones = M ∧ B1.ones = M ∧ B2.ones = M ∧ B3.ones = M := by
  have hshift : MatchAtShift M B0 B1 B2 B3 :=
    (spin_matchAt_iff_matchAtShift M B0 B1 B2 B3).mp hspin
  exact A219.parity_dichotomy h hshift

/-- Only blocks of zero flow defect are admissible in both parity states. -/
theorem parity_dichotomy_spin_defect (M : Int) (B0 B1 B2 B3 : Row)
    (h : MatchAt M B0 B1 B2 B3)
    (hspin : MatchAt M (spin B0) (spin B1) (spin B2) (spin B3)) :
    defectE M B0 B1 = 0 ∧ defectO M B2 B3 = 0 := by
  have hshift : MatchAtShift M B0 B1 B2 B3 :=
    (spin_matchAt_iff_matchAtShift M B0 B1 B2 B3).mp hspin
  exact A219.parity_dichotomy_defect h hshift

/-- A nonzero-defect even block is admissible in at most one parity state:
if it is matched at sigma = 0, its spin (the sigma = 1 state) cannot also be
matched. -/
theorem nonzero_defect_not_spin_matched (M : Int) (B0 B1 B2 B3 : Row)
    (h0 : MatchAt M B0 B1 B2 B3)
    (hnonzero : defectE M B0 B1 ≠ 0 ∨ defectO M B2 B3 ≠ 0) :
    ¬ MatchAt M (spin B0) (spin B1) (spin B2) (spin B3) := by
  intro hspin
  have hd := parity_dichotomy_spin_defect M B0 B1 B2 B3 h0 hspin
  rcases hnonzero with hE | hO
  · exact hE hd.1
  · exact hO hd.2

end A221

/-! ### Axiom audit -/

#print axioms A221.cnt_reverse
#print axioms A221.cnt_rotateRight
#print axioms A221.length_rotateRight
#print axioms A221.ones_spin
#print axioms A221.sgn_spin
#print axioms A221.Width_spin_iff
#print axioms A221.spin_matchAt_iff_matchAtShift
#print axioms A221.spin_matchAtShift_iff_matchAt
#print axioms A221.parity_dichotomy_spin
#print axioms A221.parity_dichotomy_spin_defect
#print axioms A221.nonzero_defect_not_spin_matched
