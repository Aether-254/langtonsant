import BrinkCertified
import FasciaCertified

/-! Intermediate checkpoint using only the one-sided rosters and the
width-ten fascia. Neither ramp table is used here. -/
namespace LangtonsAnt.Oblique
open Tilt

variable {a b W T : Nat} {B : Int} {s : State}

theorem Tube.brink_fascia (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) :
    46*min a b ≤ 3*W ∧
    (3*W ≤ 46*min a b → ∃ m, 0 < m ∧ a=3*m ∧ b=4*m ∧ W=46*m) := by
  have hi := h.brink_linear ha hb hn hf
  have hr := h.fascia_bounds ha hb hn hf
  unfold delta at hi
  by_cases hab : a < b
  · have := (hr.east hab).linear hab
    exact ⟨by omega,fun _ => ⟨b-a,by omega,by omega,by omega,by omega⟩⟩
  · have := (hr.south (by omega)).linear (by omega)
    exact ⟨by omega,fun _ => by omega⟩

theorem Tube.collapse_fifteen (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : W ≤ 15*min a b) : a=b := by
  by_cases hn : a=b
  · exact hn
  have := (h.brink_fascia ha hb hn hf).1
  omega

theorem Test.classify_fifteen (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hw : W ≤ 15*min a b) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  apply (Test.tube_classify_iff ha hb W).mpr
  rintro s hf ⟨T,B,h⟩
  exact (hn (h.collapse_fifteen ha hb hf hw)).elim

/-- This empties the unequal-slope search, not the diagonal search. -/
theorem Test.anyUnequal_fifteen {H : Nat} (hh : H ≤ 15) : Test.anyUnequal H = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨s,hf,a,b,T,B,ha,hb,hn,ht⟩ := (Test.anyUnequal_iff _).mp he
  exact hn (ht.collapse_fifteen ha hb hf (Nat.mul_le_mul_right _ hh))

theorem Test.unequalWords_fifteen {H : Nat} (hh : H ≤ 15) : Test.unequalWords H = [] := by
  have he := Test.anyUnequal_fifteen hh
  simp only [Test.anyUnequal,Bool.not_eq_false',List.isEmpty_iff] at he
  exact he

theorem Test.checked_above_fifteen :
    HighwayConjecture ↔ Test.chordCapture ∧ (∀ H, 15 < H → Test.anyUnequal H = false) ∧
      (∀ W, Test.diagonalCheck W = true) := by
  rw [Test.highway_iff_separated]
  refine ⟨fun ⟨hc,hu,hd⟩ => ⟨hc,fun H _ => hu H,hd⟩,?_⟩
  rintro ⟨hc,hu,hd⟩
  refine ⟨hc,fun H => ?_,hd⟩
  by_cases h : H ≤ 15
  · exact Test.anyUnequal_fifteen h
  · exact hu _ (by omega)

theorem Test.old_steep_endpoint {m : Nat} (hm : 0 < m) :
    Test.classify (Test.tube (9*m) (8*m) (116*m)) (Test.tubeCap (9*m) (8*m) (116*m)) = true :=
  Test.classify_fifteen (by omega) (by omega) (by omega) (by omega)

theorem Test.old_shallow_endpoint {m : Nat} (hm : 0 < m) :
    Test.classify (Test.tube (4*m) (5*m) (58*m)) (Test.tubeCap (4*m) (5*m) (58*m)) = true :=
  Test.classify_fifteen (by omega) (by omega) (by omega) (by omega)

#print axioms Tube.brink_fascia
#print axioms Tube.collapse_fifteen
#print axioms Test.classify_fifteen
#print axioms Test.anyUnequal_fifteen
#print axioms Test.unequalWords_fifteen
#print axioms Test.checked_above_fifteen
#print axioms Test.old_steep_endpoint
#print axioms Test.old_shallow_endpoint
end LangtonsAnt.Oblique
