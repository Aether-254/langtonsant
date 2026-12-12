import GapCombined
import GapResidues
import WallCertified

namespace LangtonsAnt.Oblique

variable {s : State} {a b W T : Nat} {B : Int}

theorem Tube.rational_gap (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) :
    72*min a b ≤ 5*W :=
  Gap.combined hn (h.wall_cost ha hb hn hf) (h.gap_price ha hb hn hf)

theorem Tube.strict_gap (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : 43*min a b < 3*W := by
  have := h.rational_gap ha hb hn hf
  omega

theorem Tube.equality_gap (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : 5*W ≤ 72*min a b) :
    (∃ k : Nat, a = 5*k ∧ b = 6*k ∧ W = 72*k) ∨
    (∃ k : Nat, a = 17*k ∧ b = 15*k ∧ W = 216*k) :=
  Gap.equality hn (h.wall_cost ha hb hn hf) (h.gap_price ha hb hn hf) hw

theorem Tube.sector_fifteen (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : W ≤ 15*min a b) :
    (a < b → a ≤ 8*(b-a) ∧ 2*(b-a) ≤ a) ∧
    (b < a → b ≤ 12*(a-b) ∧ 3*(a-b) ≤ b) :=
  Gap.sector hn (h.wall_cost ha hb hn hf) (h.gap_price ha hb hn hf) hw

theorem Tube.collapse_gap (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : 5*W < 72*min a b) :
    a = b := by
  by_cases hn : a = b
  · exact hn
  have := h.rational_gap ha hb hn hf
  omega

theorem Test.classify_below_gap (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hw : 5*W < 72*min a b) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  apply (Test.tube_classify_iff ha hb W).mpr
  rintro s hf ⟨T,B,h⟩
  exact (hn (h.collapse_gap ha hb hf hw)).elim

/-- Applies to a cyclic word in the supplied orientation.
No primitivity assumption is made on the drift or the period. -/
theorem consistent_rational_gap {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    72*min a b ≤ 5*W := by
  have hp : 0 < P := by
    cases P with
    | zero => exact (hc.2.1 rfl).elim
    | succ n => omega
  suffices ht : Tube (wordRealization P w) 0 a b B W from
    ht.rational_gap ha hb hn (wordRealization_finite P w)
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
