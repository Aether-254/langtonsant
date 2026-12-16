import RidgeBounds
import RampWestFinal
import RampSouthFinal
import BrinkCertified

/-!
All four generated rosters are closed by kernel computation. These
theorems have no hypothesis about a search, a table or a period.
-/
namespace LangtonsAnt.Oblique
open Tilt

variable {a b W T : Nat} {B : Int} {s : State}

theorem Tube.ramp_bounds (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : Ramp.Bounds a b W :=
  Ramp.bounds Ramp.West.checked Ramp.South.checked h ha hb hn hf

theorem Tube.ridge_bounds (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : Ridge.Bounds a b W :=
  (h.ramp_bounds ha hb hn hf).ridge (h.brink_price ha hb hn hf)

theorem Tube.ridge_aligned (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) :
    142*min a b ≤ 9*(W+Nat.gcd (2*min a b) (delta a b)) :=
  (h.ridge_bounds ha hb hn hf).aligned

theorem Tube.ridge_gap (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : 140*min a b ≤ 9*W :=
  ((h.ridge_bounds ha hb hn hf).gap (by unfold delta;omega)).1

theorem Tube.ridge_equality (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : 9*W ≤ 140*min a b) :
    ∃ m, 0 < m ∧ min a b=9*m ∧ max a b=11*m ∧ W=140*m :=
  Ridge.equality (h.ridge_bounds ha hb hn hf) hn hw

theorem Tube.ridge_next (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (h9 : 11*min a b ≠ 9*max a b) :
    78*min a b ≤ 5*W ∧
    (5*W ≤ 78*min a b → ∃ m, 0 < m ∧ min a b=5*m ∧ max a b=6*m ∧ W=78*m) :=
  Ridge.next_floor (h.ridge_bounds ha hb hn hf) hn h9

theorem Tube.ridge_two_rays (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : 11*W < 172*min a b) :
    (∃ m, 0 < m ∧ min a b=9*m ∧ max a b=11*m ∧ 140*m ≤ W) ∨
    (∃ m, 0 < m ∧ min a b=5*m ∧ max a b=6*m ∧ 78*m ≤ W) :=
  Ridge.two_rays (h.ridge_bounds ha hb hn hf) hn hw

theorem Tube.ridge_spectrum (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : 3*W ≤ 47*min a b) :
    Ridge.Spectrum (min a b) (delta a b) W :=
  (h.ridge_bounds ha hb hn hf).spectrum (by unfold delta;omega) hw

theorem Tube.collapse_ridge (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : 9*W < 140*min a b) : a=b := by
  by_cases hn : a=b
  · exact hn
  have := h.ridge_gap ha hb hn hf
  omega

theorem Test.classify_below_ridge (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hw : 9*W < 140*min a b) : Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  apply (Test.tube_classify_iff ha hb W).mpr
  rintro s hf ⟨T,B,h⟩
  exact (hn (h.collapse_ridge ha hb hf hw)).elim

theorem consistent_ridge_bounds {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    Ridge.Bounds a b W :=
  (tube_of_linear_word hc hv hs).ridge_bounds ha hb hn (wordRealization_finite P w)

theorem consistent_ridge_gap {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    140*min a b ≤ 9*W :=
  ((consistent_ridge_bounds ha hb hn hc hv hs).gap (by unfold delta;omega)).1

end LangtonsAnt.Oblique
