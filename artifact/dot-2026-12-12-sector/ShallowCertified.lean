import ShallowSector
import ShortWindowCertified

/-! Apply the checked thirteen-column detector. -/
namespace LangtonsAnt.Oblique
open Tilt

theorem east_detector : EastDetector := by
  intro s S N hw hb he hn
  obtain ⟨i,j,⟨hi,h₁,h₂⟩,⟨hj,h₃,h₄⟩,hg⟩ :=
    WidthTen.Certified.nonstandard_thirteen_column_gap (X := S+1) (N := N) hw hb (by omega) hn
  exact ⟨i,j,⟨hi,by omega,by omega⟩,⟨hj,by omega,by omega⟩,hg⟩

variable {s : State} {a b W T : Nat} {B : Int}

theorem Tube.costs (h : Tube s T a b B W)
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hf : FiniteSupport s.board) :
    Costs a b W := Tilt.costs east_detector h ha hb hn hf

theorem Tube.shallow_width (h : Tube s T a b B W)
    (ha : 0 < a) (hs : a < b) (hf : FiniteSupport s.board) : 40*a ≤ 3*W :=
  (h.costs ha (by omega) (by omega) hf).shallow hs

theorem Tube.uniform_width (h : Tube s T a b B W)
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hf : FiniteSupport s.board) :
    97 * min a b ≤ 8 * W := (h.costs ha hb hn hf).uniform

theorem Tube.sector_thirteen (h : Tube s T a b B W)
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hf : FiniteSupport s.board)
    (hw : W ≤ 13 * min a b) : 16*b ≤ 15*a ∧ 3*a ≤ 5*b :=
  (h.costs ha hb hn hf).sector hw

theorem Test.anyUnequal_thirteen_iff :
    Test.anyUnequal 13 = true ↔
    ∃ s : State, FiniteSupport s.board ∧ ∃ a b T : Nat, ∃ B : Int,
      0 < b ∧ 16*b ≤ 15*a ∧ 3*a ≤ 5*b ∧ Tube s T a b B (13*b) :=
  residual_iff east_detector

/-- The bound applies to a cyclic word in the supplied orientation.
No primitivity assumption is made on the drift or the period. -/
theorem consistent_costs {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    Costs a b W := by
  have hp : 0 < P := by
    cases P with
    | zero => exact (hc.2.1 rfl).elim
    | succ n => omega
  suffices ht : Tube (wordRealization P w) 0 a b B W from
    ht.costs ha hb hn (wordRealization_finite P w)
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
