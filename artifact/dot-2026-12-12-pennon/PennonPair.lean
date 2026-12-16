import PennonJump
import SparPair
import BrailNext

/-!
# A 38-update successor after a 20-update gap

Separate the final two obstructions from the origin of the
receipt. This also permits a different entry route to supply
the common guard and travel estimates.
-/
namespace LangtonsAnt.Pigment.Pennon
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

open Spar (Chart Guard Far outer center anchor middle)

theorem guard_gap (w : Span f r u v p q) (e : u+34≤v)
    (a : Chart (viewed f.toState u r p)) (g : Guard (viewed f.toState u r p))
    (b : Far (viewed f.toState u r p)) : u+38≤v := by
  have h := Mast.parity w
  apply Nat.le_of_not_gt
  intro c
  by_cases x : v=u+32+2
  · exact outer a g b (anchor w x).1
  have d : v=u+34+2 := by omega
  have i := (anchor w d).1.center (g.trace a) (by decide) (by decide)
  exact center g b i (middle (i:=32) w d (by decide) a.early i.atP)

theorem gap (z : Span f r t u o p) (l : u=t+20) (w : Span f r u v p q) : u+38≤v := by
  have y := receipt z l
  exact guard_gap w (Brail.next z (by omega) w) (Spar.receipt z (by omega))
    (Spar.guard y) (Spar.remote y.pass)


#print axioms guard_gap
#print axioms gap
end LangtonsAnt.Pigment.Pennon
