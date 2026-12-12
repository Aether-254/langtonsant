import MirrorReduction
import MirrorDictFinal

/-!
# Width-thirteen oblique classification

Both slope signs are handled: rigid east white windows control shallow
slopes, and the independent reflected black-window certificate controls
steep slopes. There is no restriction on the positive normal, or on the
speed or period of an orbit entering an oblique tube.
-/
namespace LangtonsAnt.Oblique
open Mirror

variable {s : State} {a b W T H : Nat} {B : Int}

theorem Tube.steep_cost (h : Tube s T a b B W) (hb : 0 < b) (hs : b < a)
    (hf : FiniteSupport s.board) :
    14*a ≤ W + 13*(a-b) + Nat.gcd (2*a) (a-b) :=
  steep Verified.checkedTable h hb hs hf

theorem Tube.steep_width (h : Tube s T a b B W) (hb : 0 < b) (hs : b < a)
    (hf : FiniteSupport s.board) : 14*b ≤ W :=
  SteepCost.lower (h.steep_cost hb hs hf) hs

theorem Tube.steep_boundary (h : Tube s T a b B W) (hb : 0 < b) (hs : b < a)
    (hf : FiniteSupport s.board) (hw : W ≤ 14*b) :
    W = 14*b ∧ (a-b) ∣ 2*b :=
  SteepCost.boundary (h.steep_cost hb hs hf) hs hw

theorem Tube.symmetric_cost (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) :
    14 * max a b ≤ W + 13 * Tilt.delta a b + Tilt.gap a b :=
  Verified.checkedTable.symmetric h ha hb hn hf

theorem Tube.fourteen_min (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : 14 * min a b ≤ W :=
  Verified.checkedTable.lower h ha hb hn hf

theorem Tube.boundary_fourteen (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : W ≤ 14*min a b) :
    W = 14*min a b ∧ Tilt.delta a b ∣ 2*min a b :=
  SteepCost.boundary (a := max a b) (b := min a b) (h.symmetric_cost ha hb hn hf)
    (by omega) hw

theorem Tube.collapse_below_fourteen (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : W < 14*min a b) :
    a = b ∧ ∀ j, T ≤ j →
      (B+W)/a-13 ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ (B+W)/a :=
  Verified.checkedTable.strict h ha hb hf hw

theorem Tube.standard_below_fourteen (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : W < 14*min a b) : EventuallyStandard s :=
  Verified.checkedTable.strict_standard h ha hb hf hw

theorem Test.classify_below_fourteen (ha : 0 < a) (hb : 0 < b)
    (hw : W < 14*min a b) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  apply (Test.tube_classify_iff ha hb W).mpr
  rintro s hf ⟨T,B,h⟩
  exact h.standard_below_fourteen ha hb hf hw

theorem Tube.collapse_thirteen (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : W ≤ 13*min a b) :
    a = b ∧ ∀ j, T ≤ j → B/a ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B/a+13 :=
  Verified.checkedTable.collapse h ha hb hf hw

theorem Tube.standard_of_scaled_width_thirteen (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : W ≤ 13*min a b) : EventuallyStandard s :=
  Verified.checkedTable.standard h ha hb hf hw

theorem oriented_thirteen_iff (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ OrientedTube 13 s :=
  Verified.checkedTable.oriented hf

theorem Test.anyUnequal_thirteen (hh : H ≤ 13) : Test.anyUnequal H = false :=
  Verified.checkedTable.empty hh

theorem Test.unequalWords_thirteen (hh : H ≤ 13) : Test.unequalWords H = [] := by
  have he := Test.anyUnequal_thirteen hh
  simp only [Test.anyUnequal,Bool.not_eq_false',List.isEmpty_iff] at he
  exact he

theorem Test.classify_thirteen (ha : 0 < a) (hb : 0 < b) (hw : W ≤ 13*min a b) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true :=
  Verified.checkedTable.checked ha hb hw

theorem Test.checked_above_thirteen :
    HighwayConjecture ↔ Test.chordCapture ∧ (∀ H, 13 < H → Test.anyUnequal H = false) ∧
      (∀ W, 13 < W → Test.diagonalCheck W = true) :=
  Verified.checkedTable.reduction

/-- Applies to a cyclic word in the supplied orientation.
No primitivity assumption is made on the drift or the period. -/
theorem consistent_fourteen_min {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    14 * min a b ≤ W := by
  have hp : 0 < P := by
    cases P with
    | zero => exact (hc.2.1 rfl).elim
    | succ n => omega
  suffices ht : Tube (wordRealization P w) 0 a b B W from
    ht.fourteen_min ha hb hn (wordRealization_finite P w)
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
