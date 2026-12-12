import CrownPrice
import RecordCertified

namespace LangtonsAnt.Oblique
variable {s : State} {a b W T : Nat} {B : Int}

theorem Tube.crown_price (h : Tube s T a b B W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) : Crown.Price a b W :=
  Crown.price WidthTen.GeneratedDict.checkedRoster WidthTen.Certified.timedRoster
    Record.East.safe h ha hab hf

theorem Tube.shallow_crown (h : Tube s T a b B W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) :
    29*a ≤ 2*W ∧ (5*(b-a) ≤ a → 44*a ≤ 3*W) ∧
    (2*W ≤ 29*a → ∃ m : Nat, a=4*m ∧ b=5*m ∧ W=58*m) :=
  Crown.combined hab (h.wall_cost ha (by omega) (by omega) hf)
    (h.gap_price ha (by omega) (by omega) hf) (h.crown_price ha hab hf)

theorem Tube.crown_gap (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) :
    29*min a b ≤ 2*W := by
  by_cases hh : a < b
  · have := (h.shallow_crown ha hh hf).1
    omega
  · have := (h.steep_record hb (by omega) hf).2.1
    omega

theorem Tube.crown_equality (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : 2*W ≤ 29*min a b) :
    (∃ m : Nat, a=4*m ∧ b=5*m ∧ W=58*m) ∨
    (∃ m : Nat, a=9*m ∧ b=8*m ∧ W=116*m) := by
  by_cases hh : a < b
  · exact .inl ((h.shallow_crown ha hh hf).2.2 (by omega))
  · exact .inr ((h.steep_record hb (by omega) hf).2.2 (by omega))

theorem Tube.collapse_crown (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : 2*W < 29*min a b) : a = b := by
  by_cases hn : a = b
  · exact hn
  have := h.crown_gap ha hb hn hf
  omega

theorem Tube.collapse_first_record (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : 9*W ≤ 130*min a b) : a = b :=
  h.collapse_crown ha hb hf (by omega)

theorem Test.classify_below_crown (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hw : 2*W < 29*min a b) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  apply (Test.tube_classify_iff ha hb W).mpr
  rintro s hf ⟨T,B,h⟩
  exact (hn (h.collapse_crown ha hb hf hw)).elim

/-- No primitivity assumption is made on the drift or the period. -/
theorem consistent_crown_gap {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    29*min a b ≤ 2*W := by
  have hp : 0 < P := by
    cases P with
    | zero => exact (hc.2.1 rfl).elim
    | succ n => omega
  suffices ht : Tube (wordRealization P w) 0 a b B W from
    ht.crown_gap ha hb hn (wordRealization_finite P w)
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
