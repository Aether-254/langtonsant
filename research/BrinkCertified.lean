import BrinkPrice
import BrinkLowerFinal
import BrinkUpperFinal
import LinearWordTube

namespace LangtonsAnt.Oblique
open Twelve.Energy.Brink Tilt

theorem Brink.lower : Brink.Valid false 3 := by
  obtain ⟨hn,hq,hz,hw⟩ := Lower.initial
  exact ⟨Lower.size,Lower.budget,Lower.rows,Lower.target,Lower.allRows,hn,hq,hz,hw⟩

theorem Brink.upper : Brink.Valid true 11 := by
  obtain ⟨hn,hq,hz,hw⟩ := Upper.initial
  exact ⟨Upper.size,Upper.budget,Upper.rows,Upper.target,Upper.allRows,hn,hq,hz,hw⟩

variable {a b W T : Nat} {B : Int} {s : State}

theorem Tube.brink_price (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) :
    16*min a b ≤ W+delta a b+Nat.gcd (2*min a b) (delta a b) :=
  Brink.price Brink.lower Brink.upper h ha hb hn hf

theorem Tube.brink_linear (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b)
    (hn : a ≠ b) (hf : FiniteSupport s.board) :
    16*min a b ≤ W+2*delta a b :=
  Brink.Price.linear (a:=a) (b:=b) (W:=W) (h.brink_price ha hb hn hf) hn

theorem consistent_brink_price {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    16*min a b ≤ W+delta a b+Nat.gcd (2*min a b) (delta a b) :=
  (tube_of_linear_word hc hv hs).brink_price ha hb hn (wordRealization_finite P w)

#print axioms Brink.lower
#print axioms Brink.upper
#print axioms Tube.brink_price
#print axioms Tube.brink_linear
#print axioms consistent_brink_price
end LangtonsAnt.Oblique
