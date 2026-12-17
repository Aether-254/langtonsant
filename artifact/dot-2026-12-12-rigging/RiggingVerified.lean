import RiggingBounds
import TopsailVerified
import BowlineClose

/-!
# At most one new diagonal level per fourteen updates, up to terminal allowances

No trigger failure, direction of future travel, or existence
of any record beyond the observed time interval is needed.
-/
namespace LangtonsAnt.Pigment.Rigging
open Palette Inlet Tack
open Cairn (chart)
variable {f : FiniteState} {r : Direction} {o p : Point} {H : Int} {t u v w : Nat}

theorem no44 (f : FiniteState) : No44 f := by
  intro r t u v o p q z l y
  exact Bowline.exclusion z l y

theorem rate (f : FiniteState) : Topsail.Rule f (2*radius f+3) 28 18 4 :=
  tariff (Topsail.costs f) (no44 f)

theorem steps (z : Train f.toState r t o u p w)
    (b : 2*(radius f:Int)+3<Bight.level r o) (n : Nat)
    (h : Bight.level r p=Bight.level r o+2*(n:Int)) :
    t+28*n≤u+18 := count (Topsail.costs f) (no44 f) z b n h

theorem window (z : High f t r o) (l : t≤v) :
    14*(Bight.level r (run f.toState v).pos-Bight.level r o) ≤ (v:Int)-t+
      (if (Bight.level r (run f.toState v).pos-Bight.level r o)%2=0 then 18 else 5) :=
  fromRecord (Topsail.costs f) (no44 f) z l

theorem frontier (b : 2*(radius f:Int)+3<H)
    (g : ∀ i<t, Bight.level r (run f.toState i).pos<H) (l : t≤v) :
    14*(Bight.level r (run f.toState v).pos-H) ≤ (v:Int)-t+
      (if (Bight.level r (run f.toState v).pos-H)%2=0 then 18
       else if (H+1)%2=axisParity (chart f.toState r) then 5 else 31) :=
  untouched (Topsail.costs f) (no44 f) b g l

#print axioms no44
#print axioms rate
#print axioms steps
#print axioms window
#print axioms frontier
end LangtonsAnt.Pigment.Rigging
