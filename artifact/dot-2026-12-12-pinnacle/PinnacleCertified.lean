import PinnaclePreflight
import PinnacleEastFinal

namespace LangtonsAnt.Oblique

variable {s : State} {a b W T : Nat} {B : Int}

theorem Tube.pinnacle_price (h : Tube s T a b B W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) : Pinnacle.Price a b W :=
  Pinnacle.price WidthTen.GeneratedDict.checkedRoster WidthTen.Certified.timedRoster
    Pinnacle.East.safe Wall.gates.pale h ha hab hf

theorem Tube.shallow_pinnacle (h : Tube s T a b B W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) :
    44*a ≤ 3*W ∧ (3*W ≤ 44*a →
      (∃ m : Nat, a=6*m ∧ b=7*m ∧ W=88*m) ∨
      (∃ m : Nat, a=9*m ∧ b=11*m ∧ W=132*m)) :=
  h.shallow_pinnacle_of WidthTen.GeneratedDict.checkedRoster WidthTen.Certified.timedRoster
    Pinnacle.East.safe ha hab hf

theorem Tube.pinnacle_gap (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) : 218 * min a b ≤ 15*W :=
  (h.pinnacle_of WidthTen.GeneratedDict.checkedRoster WidthTen.Certified.timedRoster
    Pinnacle.East.safe ha hb hn hf).1

theorem Tube.pinnacle_equality (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) (hw : 15*W ≤ 218*min a b) :
    ∃ m : Nat, a=17*m ∧ b=15*m ∧ W=218*m :=
  (h.pinnacle_of WidthTen.GeneratedDict.checkedRoster WidthTen.Certified.timedRoster
    Pinnacle.East.safe ha hb hn hf).2 hw

theorem Tube.collapse_pinnacle (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : 15*W < 218*min a b) : a = b := by
  by_cases hn : a = b
  · exact hn
  have := h.pinnacle_gap ha hb hn hf
  omega

theorem Tube.collapse_at_crown (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hf : FiniteSupport s.board) (hw : 2*W ≤ 29*min a b) : a = b :=
  h.collapse_pinnacle ha hb hf (by omega)

theorem Test.classify_below_pinnacle (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b)
    (hw : 15*W < 218*min a b) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  apply (Test.tube_classify_iff ha hb W).mpr
  rintro s hf ⟨T,B,h⟩
  exact (hn (h.collapse_pinnacle ha hb hf hw)).elim

/-- No primitivity assumption is made on the drift or the period. -/
theorem consistent_pinnacle_gap {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    218*min a b ≤ 15*W := by
  have hp : 0 < P := by
    cases P with
    | zero => exact (hc.2.1 rfl).elim
    | succ n => omega
  suffices ht : Tube (wordRealization P w) 0 a b B W from
    ht.pinnacle_gap ha hb hn (wordRealization_finite P w)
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
