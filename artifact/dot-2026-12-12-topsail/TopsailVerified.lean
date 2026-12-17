import TopsailBounds
import TopsailPair
import HalyardOnly

/-!
# Twenty-seven updates per two fresh levels, without extra hypotheses

HALYARD supplies the pending-pair receipt. The conclusion does
not require another record beyond the measured endpoint, a
monotone path, or exclusion of the two-mark augmentation.
-/
namespace LangtonsAnt.Pigment.Topsail
open Palette Inlet Tack
open Cairn (chart)
variable {f : FiniteState} {r : Direction} {o p : Point} {H : Int} {t u v w : Nat}

theorem handoff (f : FiniteState) : Handoff f := by
  intro r t u v j o p q b z l y d a
  exact Halyard.delay z l y d a

theorem costs (f : FiniteState) : Costs f := by
  intro r t u v o p q z l y
  exact pair (handoff f) z l y

theorem rate (f : FiniteState) : Rule f (2*radius f+3) 27 17 2 := tariff (costs f)

theorem steps (z : Train f.toState r t o u p w)
    (b : 2*(radius f:Int)+3<Bight.level r o) (n : Nat)
    (h : Bight.level r p=Bight.level r o+2*(n:Int)) :
    t+27*n≤u+17 := count (costs f) z b n h

theorem window (z : High f t r o) (l : t≤v) :
    27*(Bight.level r (run f.toState v).pos-Bight.level r o) ≤ 2*((v:Int)-t)+
      (if (Bight.level r (run f.toState v).pos-Bight.level r o)%2=0 then 34 else 9) :=
  fromRecord (costs f) z l

theorem frontier (b : 2*(radius f:Int)+3<H)
    (g : ∀ i<t, Bight.level r (run f.toState i).pos<H) (l : t≤v) :
    27*(Bight.level r (run f.toState v).pos-H) ≤ 2*((v:Int)-t)+
      (if (Bight.level r (run f.toState v).pos-H)%2=0 then 34
       else if (H+1)%2=axisParity (chart f.toState r) then 9 else 59) :=
  untouched (costs f) b g l

#print axioms handoff
#print axioms costs
#print axioms rate
#print axioms steps
#print axioms window
#print axioms frontier
end LangtonsAnt.Pigment.Topsail
