import LedgePrice
import LedgeFinal
import LinearWordTube

namespace LangtonsAnt.Oblique
open Twelve.Energy.Ledge

theorem Ledge.checked : Ledge.Valid := by
  obtain ⟨hn,hq,hz,hw⟩ := Certified.initial
  exact ⟨Certified.size,Certified.budget,Certified.rows,Certified.target,
    Certified.allRows,hn,hq,hz,hw⟩

variable {s : State} {a b T W : Nat} {B : Int}

theorem Tube.ledge_price (h : Tube s T a b B W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) : 16*a ≤ W+Nat.gcd (2*a) (b-a) :=
  Ledge.price Ledge.checked h ha hab hf

theorem consistent_ledge_price {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hab : a < b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    16*a ≤ W+Nat.gcd (2*a) (b-a) :=
  (tube_of_linear_word hc hv hs).ledge_price ha hab (wordRealization_finite P w)

#print axioms Ledge.checked
#print axioms Tube.ledge_price
#print axioms consistent_ledge_price
end LangtonsAnt.Oblique
