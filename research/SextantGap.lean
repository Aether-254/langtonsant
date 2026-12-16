import SextantCentre
import EdgeGap

/-! The code size depends on the seven quotas, not on the size of the
certificate that proves them. Keep the book explicit until the table closes. -/
namespace LangtonsAnt.Oblique.Flow.Sextant
open Tilt

def volume := limitFor rate

set_option maxRecDepth 4096 in
theorem volume_size : 2^230 < volume ∧ volume + 18 < 2^231 := by decide +kernel

theorem volume_pos : 0 < volume := Nat.lt_trans (Nat.pow_pos (by decide)) volume_size.1

variable {C : Roof.Credit} {s : State} {a b T W : Nat} {L : Int}

theorem Book.controls (hc : Book C) (bud : Budgets) : Controls rate := by
  intro s A B X Y w hl hr
  exact hc.quotas w bud hl hr

theorem Book.price (hc : Book C) (bud : Budgets) (h : Tube s T a b L W)
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hf : FiniteSupport s.board) :
    PriceFor rate a b W := price_for (hc.controls bud) h ha hb hn hf

theorem Book.uniform (hc : Book C) (bud : Budgets) (h : Tube s T a b L W)
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hf : FiniteSupport s.board)
    (gap : 16*min a b + delta a b ≤ W) :
    2*min a b ≤ (volume+18)*(W-16*min a b) :=
  (hc.price bud h ha hb hn hf).uniform volume_pos hn gap

theorem Book.dyadic (hc : Book C) (bud : Budgets) (h : Tube s T a b L W)
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hf : FiniteSupport s.board)
    (gap : 16*min a b + delta a b ≤ W) :
    min a b < 2^230*(W-16*min a b) :=
  (hc.price bud h ha hb hn hf).dyadic (p:=230) volume_pos volume_size.2 hn gap

#print axioms volume_size
#print axioms Book.controls
#print axioms Book.price
#print axioms Book.uniform
#print axioms Book.dyadic
end LangtonsAnt.Oblique.Flow.Sextant
