import ArcPrice
import ArcFinal
import LinearWordTube

namespace LangtonsAnt.Oblique
open Twelve.Energy.Arc.Certified in
theorem Arc.checked : Arc.Valid :=
  ⟨size,budget,rows,target,allRows,initial⟩

variable {s : State} {a b T W P : Nat} {L : Int} {w : Nat → Bool}

theorem Tube.arc_price (h : Tube s T a b L W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) :
    16*a + 2*(b-a) ≤ W + Nat.gcd (2*a) (b-a) :=
  Arc.price Arc.checked h ha hab hf

theorem Tube.arc_linear (h : Tube s T a b L W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) : 15*a + b ≤ W := by
  have := h.arc_price ha hab hf
  have := Nat.gcd_le_right (2*a) (show 0 < b-a by omega)
  omega

theorem Test.classify_rising (ha : 0 < a) (hab : a < b)
    (hw : W + Nat.gcd (2*a) (b-a) < 16*a + 2*(b-a)) :
    Test.classify (Test.tube a b W) (Test.tubeCap a b W) = true := by
  apply (Test.tube_classify_iff ha (by omega) W).mpr
  rintro s hf ⟨T,L,h⟩
  have := h.arc_price ha hab hf
  omega

theorem consistent_arc_linear (ha : 0 < a) (hab : a < b)
    (hc : ConsistentWord P w) (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → L ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ L + W) :
    15*a + b ≤ W :=
  (tube_of_linear_word hc hv hs).arc_linear ha hab (wordRealization_finite P w)

#print axioms Arc.checked
#print axioms Tube.arc_price
#print axioms Tube.arc_linear
#print axioms Test.classify_rising
#print axioms consistent_arc_linear
end LangtonsAnt.Oblique
