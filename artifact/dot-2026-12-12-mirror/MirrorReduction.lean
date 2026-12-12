import MirrorSteep
import FlatLower
import CertifiedWidthTwelve

/-!
The finite mirror table is a separate input to this file. The final
module supplies it by reduction, with no external computation trusted.
-/
namespace LangtonsAnt.Oblique
open Mirror Subband.ProjectedControl

/-- A normalized tube may choose arbitrary positive integer coefficients
in any quarter-turn frame. Its transverse width is measured in units of
the *smaller* coefficient. -/
def OrientedTube (H : Nat) (s : State) : Prop :=
  ∃ r : Direction, ∃ a b T : Nat, ∃ B : Int,
    0 < a ∧ 0 < b ∧ Tube (rotateState r s) T a b B (H*min a b)

theorem oriented_of_span {H : Nat} {s : State} (h : OrientedSpan H s) : OrientedTube H s := by
  obtain ⟨r,B,T,ht⟩ := h
  refine ⟨r,1,1,T,B,by decide,by decide,?_⟩
  simpa only [Tube,linear,Int.natCast_one,Int.one_mul,Nat.min_self,Nat.mul_one,weight] using ht

namespace Mirror
variable {D : WidthTen.Row → Prop} {s : State} {a b W T H : Nat} {B : Int}

theorem Table.symmetric (tab : Table D) (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) :
    SteepCost (max a b) (min a b) W := by
  by_cases he : a < b
  · rw [Nat.max_eq_right (by omega : a ≤ b),Nat.min_eq_left (by omega : a ≤ b)]
    exact h.flat_cost ha he hf
  · rw [Nat.max_eq_left (by omega : b ≤ a),Nat.min_eq_right (by omega : b ≤ a)]
    exact steep tab h hb (by omega) hf

theorem Table.lower (tab : Table D) (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : 14 * min a b ≤ W :=
  (tab.symmetric h ha hb hn hf).lower (by omega)

theorem Table.strict (tab : Table D) (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : W < 14*min a b) :
    a = b ∧ ∀ j, T ≤ j →
      (B+W)/a-13 ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ (B+W)/a := by
  by_cases he : a=b
  · subst b
    refine ⟨rfl,?_⟩
    intro j hj
    obtain ⟨hl,hu⟩ := h j hj
    have he : linear a a (run s j).pos = weight (run s j).pos * (a:Int) := by
      unfold linear weight
      rw [← Int.mul_add, Int.mul_comm]
    rw [he] at hl hu
    have hp : 0 < (a:Int) := by omega
    refine ⟨?_,(Int.le_ediv_iff_mul_le hp).mpr hu⟩
    have hs : (B+W)/(a:Int) < weight (run s j).pos+14 := by
      apply (Int.ediv_lt_iff_lt_mul hp).mpr
      rw [Int.add_mul]
      omega
    omega
  · have := tab.lower h ha hb he hf
    omega

theorem Table.strict_standard (tab : Table D) (h : Tube s T a b B W)
    (ha : 0 < a) (hb : 0 < b) (hf : FiniteSupport s.board) (hw : W < 14*min a b) :
    EventuallyStandard s := by
  apply Twelve.Certified.span_thirteen_standard hf ((B+W)/a-13) T
  intro j hj
  have := (tab.strict h ha hb hf hw).2 j hj
  omega

theorem Table.collapse (tab : Table D) (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : W ≤ 13*min a b) :
    a = b ∧ ∀ j, T ≤ j → B/a ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B/a+13 := by
  by_cases he : a=b
  · subst b
    exact ⟨rfl,h.diagonal (H := 13) ha (by omega)⟩
  · have := tab.lower h ha hb he hf
    omega

theorem Table.standard (tab : Table D) (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : W ≤ 13*min a b) : EventuallyStandard s :=
  Twelve.Certified.span_thirteen_standard hf (B/a) T (tab.collapse h ha hb hf hw).2

theorem Table.oriented (tab : Table D) (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ OrientedTube 13 s := by
  rw [Twelve.Certified.oriented_span_thirteen_iff hf]
  refine ⟨oriented_of_span,?_⟩
  rintro ⟨r,a,b,T,B,ha,hb,h⟩
  exact ⟨r,B/a,T,(tab.collapse h ha hb (finiteSupport_rotate hf r) (Nat.le_refl _)).2⟩

theorem Table.empty (tab : Table D) (hh : H ≤ 13) : Test.anyUnequal H = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨s,hf,a,b,T,B,ha,hb,hn,ht⟩ := (Test.anyUnequal_iff _).mp he
  exact hn (tab.collapse ht ha hb hf (Nat.mul_le_mul_right _ hh)).1

theorem Table.checked (tab : Table D) (ha : 0 < a) (hb : 0 < b) (hw : W ≤ 13*min a b) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  apply (Test.tube_classify_iff ha hb W).mpr
  rintro s hf ⟨T,B,h⟩
  exact tab.standard h ha hb hf hw

theorem Table.reduction (tab : Table D) :
    HighwayConjecture ↔ Test.chordCapture ∧ (∀ H, 13 < H → Test.anyUnequal H = false) ∧
      (∀ W, 13 < W → Test.diagonalCheck W = true) := by
  rw [Test.highway_iff_separated]
  constructor
  · rintro ⟨hc,hu,hd⟩
    exact ⟨hc,fun H _ => hu H,fun W _ => hd W⟩
  · rintro ⟨hc,hu,hd⟩
    refine ⟨hc,fun H => ?_,fun W => ?_⟩
    · by_cases h : H ≤ 13
      · exact tab.empty h
      · exact hu _ (by omega)
    · by_cases h : W ≤ 13
      · exact tab.checked (a := 1) (b := 1) (by decide) (by decide) (by omega)
      · exact hd _ (by omega)

end Mirror
end LangtonsAnt.Oblique
