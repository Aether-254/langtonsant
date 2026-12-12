import RecordPrice
import ExitCertified
import RecordEastFinal

namespace LangtonsAnt.Oblique
variable {s : State} {a b W T : Nat} {B : Int}

theorem Tube.fresh_record_price (h : Tube s T a b B W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) : Record.Price a b W :=
  Record.price WidthTen.GeneratedDict.checkedRoster WidthTen.Certified.timedRoster
    Record.East.safe h ha hab hf

theorem Tube.shallow_record (h : Tube s T a b B W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) :
    130*a ≤ 9*W ∧ (5*(b-a) ≤ a → 160*a ≤ 11*W) ∧
    (9*W ≤ 130*a → ∃ m : Nat, a=9*m ∧ b=11*m ∧ W=130*m) :=
  Record.combined hab (h.wall_cost ha (by omega) (by omega) hf)
    (h.gap_price ha (by omega) (by omega) hf) (h.fresh_record_price ha hab hf)

theorem Tube.record_gap (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) :
    130*min a b ≤ 9*W := by
  by_cases hh : a < b
  · have := (h.shallow_record ha hh hf).1
    omega
  · have := (h.steep_record hb (by omega) hf).2.1
    omega

theorem Tube.record_equality (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : 9*W ≤ 130*min a b) :
    ∃ m : Nat, a=9*m ∧ b=11*m ∧ W=130*m := by
  by_cases hh : a < b
  · exact (h.shallow_record ha hh hf).2.2 (by omega)
  · have := (h.steep_record hb (by omega) hf).2.1
    omega

theorem Tube.collapse_record (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : 9*W < 130*min a b) : a = b := by
  by_cases hn : a = b
  · exact hn
  have := h.record_gap ha hb hn hf
  omega

theorem Tube.collapse_old_threshold (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : 5*W ≤ 72*min a b) : a = b :=
  h.collapse_record ha hb hf (by omega)

theorem Test.classify_below_record (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hw : 9*W < 130*min a b) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  apply (Test.tube_classify_iff ha hb W).mpr
  rintro s hf ⟨T,B,h⟩
  exact (hn (h.collapse_record ha hb hf hw)).elim

/-- No primitivity assumption is made on the drift or the period. -/
theorem consistent_record_gap {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    130*min a b ≤ 9*W := by
  have hp : 0 < P := by
    cases P with
    | zero => exact (hc.2.1 rfl).elim
    | succ n => omega
  suffices ht : Tube (wordRealization P w) 0 a b B W from
    ht.record_gap ha hb hn (wordRealization_finite P w)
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
