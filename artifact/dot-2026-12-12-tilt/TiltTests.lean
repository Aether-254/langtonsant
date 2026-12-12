import TiltNormal
import ShapeReduction

/-!
# Consequences for finite tests and cyclic words

These are symbolic consequences; the huge finite classifiers themselves
are not evaluated. For H ≤ 12 the unequal-slope search is empty.
-/
namespace LangtonsAnt.Oblique

variable {s : State} {a b W T H P : Nat} {B : Int} {w : Nat → Bool}

theorem Tube.diagonal (h : Tube s T a a B W) (ha : 0 < a)
    (hw : W ≤ H*a) :
    ∀ j, T ≤ j → B/a ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B/a + H := by
  intro j hj
  obtain ⟨hl,hu⟩ := h j hj
  have he : linear a a (run s j).pos = weight (run s j).pos * (a:Int) := by
    unfold linear weight
    rw [← Int.mul_add, Int.mul_comm]
  rw [he] at hl hu
  have hp : 0 < (a:Int) := by omega
  refine ⟨Int.ediv_le_of_le_mul hp hl,?_⟩
  rw [← Int.add_mul_ediv_right B (H:Int) (by omega : (a:Int) ≠ 0)]
  apply (Int.le_ediv_iff_mul_le hp).mpr
  have hw' := Int.ofNat_le.mpr hw
  rw [Int.natCast_mul] at hw'
  omega

theorem Tube.collapse_twelve (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : W ≤ 12 * min a b) :
    a = b ∧ ∀ j, T ≤ j → B/a ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B/a + 12 := by
  by_cases he : a=b
  · subst b
    exact ⟨rfl, h.diagonal (H := 12) ha (by omega)⟩
  · have := h.unequal_width ha hb he hf
    omega

theorem Test.anyUnequal_twelve (hh : H ≤ 12) : Test.anyUnequal H = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨s,hf,a,b,T,B,ha,hb,hn,ht⟩ := (Test.anyUnequal_iff _).mp he
  exact hn (ht.collapse_twelve ha hb hf (Nat.mul_le_mul_right _ hh)).1

theorem Test.unequalWords_twelve (hh : H ≤ 12) : Test.unequalWords H = [] := by
  have he := Test.anyUnequal_twelve hh
  simp only [Test.anyUnequal,Bool.not_eq_false', List.isEmpty_iff] at he
  exact he

theorem Test.checked_above_twelve :
    HighwayConjecture ↔ Test.chordCapture ∧ (∀ H, 12 < H → Test.anyUnequal H = false) ∧
      (∀ W, Test.diagonalCheck W = true) := by
  rw [Test.highway_iff_separated]
  constructor
  · rintro ⟨hc,hu,hd⟩
    exact ⟨hc,fun H _ => hu H,hd⟩
  · rintro ⟨hc,hu,hd⟩
    refine ⟨hc,fun H => ?_,hd⟩
    by_cases h : H ≤ 12
    · exact Test.anyUnequal_twelve h
    · exact hu _ (by omega)

/-- The input checks only the first period, with any nonzero tangent
displacement (not necessarily primitive). -/
theorem consistent_lower (ha : 0 < a) (hb : 0 < b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    Tilt.Lower a b W := by
  have hp : 0 < P := by
    cases P with
    | zero => exact (hc.2.1 rfl).elim
    | succ n => omega
  suffices ht : Tube (wordRealization P w) 0 a b B W from
    ht.lower ha hb (wordRealization_finite P w)
  intro t _
  rw [hc.realization_run hp]
  let i := P*(2*P)+t
  change B ≤ linear a b (wordPos (repeatWord P w) i) ∧
    linear a b (wordPos (repeatWord P w) i) ≤ B + W
  have hi := Nat.mod_lt i hp
  have hf : wordPos (repeatWord P w) (i%P) = wordPos w (i%P) :=
    congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hi))
  rw [repeatWord_position hc.1 i,hf]
  have he := Test.linear_offset a b (wordPos w (i%P)) (wordDrift P w) (i/P)
  rw [hv,Int.mul_zero,Int.add_zero] at he
  rw [show addPoint (wordPos w (i%P)) (scalePoint (wordDrift P w) (i/P : Nat)) =
    Test.offset (wordPos w (i%P)) (wordDrift P w) (i/P) by rfl,he]
  exact hs _ hi

end LangtonsAnt.Oblique
