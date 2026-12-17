import HalyardFloor
import BoomOuter

/-!
# Closing the lower corridor

The unused base color at index 28 is still white at 36
if the base is visited then. Both side approaches at 37 fail.
-/
namespace LangtonsAnt.Pigment.Halyard
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)


theorem quiet36 (a : Panel s) (c : Quiet s) : (run s 36).pos≠(0,0) := by
  intro h
  apply Boom.low a.reach
  refine Boom.horizontal (i:=35) h (Boom.even a.reach.chart (by decide)) ?_
  intro v
  have m := c 35 (by decide)
  rw [v] at m;exact absurd m (by decide)

theorem plain37 (a : Panel s) (c : Quiet s) : (run s 37).pos≠(0,-1) := by
  apply Boom.blocked (i:=35) (x:=0) (y:=-2) (Boom.even a.reach.chart (by decide))
    (by rw [show (-2:Int)+2=0 by decide];exact quiet36 a c) (floor35 a)
  intro h
  refine (Spar.carry (k:=28) (by decide) h ?_).trans a.reach.base
  intro i b l g
  have m := Mast.equal (g.trans h.symm)
  rcases (show i=28 ∨ i=32 by omega) with rfl|rfl
  · exact a.reach.limit (by decide) (by decide) g
  exact floor32 a g

#print axioms quiet36
#print axioms plain37
end LangtonsAnt.Pigment.Halyard
