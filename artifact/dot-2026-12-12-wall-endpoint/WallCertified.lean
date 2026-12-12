import WallPrice
import MirrorCertified
import WallEastFinal
import WallSouthFinal

namespace LangtonsAnt.Oblique
open Subband.ProjectedControl

theorem Wall.gates : Wall.Gates :=
  ⟨Wall.white_of_safe WidthTen.GeneratedDict.checkedRoster WidthTen.Certified.timedRoster
      Wall.East.safe,
   Wall.black_of_safe Mirror.Verified.checkedTable
      (Wall.timed_of_chunks (by decide) Mirror.Verified.allChunks) Wall.South.safe⟩

variable {s : State} {a b W T H : Nat} {B : Int}

theorem Tube.wall_cost (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) :
    14 * max a b ≤ W + (if a < b then 11 else 10) * Tilt.delta a b + Tilt.gap a b :=
  Wall.gates.price h ha hb hn hf

theorem Tube.wall_slope (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) :
    14 * min a b + 2 * Tilt.delta a b ≤ W ∧ (b < a → 14*b + 3*(a-b) ≤ W) :=
  (Wall.gates.price h ha hb hn hf).linear hn

theorem Tube.collapse_fourteen (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : W ≤ 14*min a b) :
    a = b ∧ ∀ j, T ≤ j → B/a ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B/a+14 :=
  Wall.gates.collapse h ha hb hf hw

theorem oriented_fourteen_iff (hf : FiniteSupport s.board) :
    OrientedTube 14 s ↔ OrientedSpan 14 s :=
  Wall.gates.oriented hf

theorem Test.anyUnequal_fourteen (hh : H ≤ 14) : Test.anyUnequal H = false :=
  Wall.gates.empty hh

theorem Test.unequalWords_fourteen (hh : H ≤ 14) : Test.unequalWords H = [] := by
  have he := Test.anyUnequal_fourteen hh
  simp only [Test.anyUnequal,Bool.not_eq_false',List.isEmpty_iff] at he
  exact he

theorem Test.checked_above_wall :
    HighwayConjecture ↔ Test.chordCapture ∧ (∀ H, 14 < H → Test.anyUnequal H = false) ∧
      (∀ W, 13 < W → Test.diagonalCheck W = true) :=
  Wall.gates.reduction

/-- Applies to a cyclic word in the supplied orientation.
No primitivity assumption is made on the drift or the period. -/
theorem consistent_wall_cost {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    14 * max a b ≤ W + (if a < b then 11 else 10) * Tilt.delta a b + Tilt.gap a b := by
  have hp : 0 < P := by
    cases P with
    | zero => exact (hc.2.1 rfl).elim
    | succ n => omega
  suffices ht : Tube (wordRealization P w) 0 a b B W from
    ht.wall_cost ha hb hn (wordRealization_finite P w)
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
