import VentBounds
import ArcCertified
import RampSouthFinal

/-! All external evidence except the four-phase Vent table is discharged here. -/
namespace LangtonsAnt.Oblique.Vent
open Tilt
variable {s : State} {a b W T H P : Nat} {L : Int} {w : Nat → Bool}

theorem Valid.bounds (ht : Valid) (h : Tube s T a b L W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : Bounds a b W := by
  by_cases hab : a < b
  · unfold Bounds delta
    rw [Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
    exact Arc.price Arc.checked h ha hab hf
  have hba : b < a := by omega
  exact combine (price ht h hb hba hf) (Ramp.falling Ramp.South.checked h hb hba hf) hba

theorem Valid.collapse (ht : Valid) (h : Tube s T a b L W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : W ≤ 16*min a b) :
    a=b ∧ ∀ j, T ≤ j → L/a ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ L/a + 16 := by
  by_cases he : a=b
  · subst b;exact ⟨rfl,h.diagonal (H:=16) ha (by omega)⟩
  exact (Nat.not_lt.mpr hw ((ht.bounds h ha hb he hf).strict he)).elim

theorem Valid.classify (ht : Valid) (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hw : W + Nat.gcd (2*min a b) (delta a b) < 16*min a b + 2*delta a b) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  apply (Test.tube_classify_iff ha hb W).mpr
  rintro s hf ⟨T,L,h⟩
  exact ((Nat.not_le.mpr hw) (ht.bounds h ha hb hn hf)).elim

theorem Valid.noUnequal (ht : Valid) (hh : H ≤ 16) : Test.anyUnequal H = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨s,hf,a,b,T,L,ha,hb,hn,h⟩ := (Test.anyUnequal_iff H).mp he
  exact hn (ht.collapse h ha hb hf (Nat.mul_le_mul_right _ hh)).1

theorem Valid.words (ht : Valid) (hh : H ≤ 16) : Test.unequalWords H = [] := by
  have h := ht.noUnequal hh
  simp only [Test.anyUnequal,Bool.not_eq_false',List.isEmpty_iff] at h
  exact h

theorem Valid.reduction (ht : Valid) :
    HighwayConjecture ↔ Test.chordCapture ∧ (∀ H, 16 < H → Test.anyUnequal H = false) ∧
      (∀ W, Test.diagonalCheck W = true) := by
  rw [Test.highway_iff_separated]
  constructor
  · rintro ⟨hc,hu,hd⟩
    exact ⟨hc,fun H _ => hu H,hd⟩
  · rintro ⟨hc,hu,hd⟩
    refine ⟨hc,fun H => ?_,hd⟩
    by_cases h : H ≤ 16
    · exact ht.noUnequal h
    · exact hu H (by omega)

theorem Valid.consistent (ht : Valid) (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hc : ConsistentWord P w) (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → L ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ L + W) :
    Bounds a b W :=
  ht.bounds (tube_of_linear_word hc hv hs) ha hb hn (wordRealization_finite P w)

#print axioms Valid.bounds
#print axioms Valid.collapse
#print axioms Valid.reduction
#print axioms Valid.consistent
end LangtonsAnt.Oblique.Vent
