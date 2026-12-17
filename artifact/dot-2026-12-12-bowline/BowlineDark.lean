import BowlineLatch
import ReeveLoop

/-!
# The black corner forces a visit at index 33

Without that visit the upper central cell would have to
be consumed only four steps before index 41. REEVE's
central loop excludes that possibility.
-/
namespace LangtonsAnt.Pigment.Bowline
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)

theorem side35 (a : Panel s) (c : Quiet s) (x : (run s 33).pos≠(-2,1)) :
    (run s 35).pos≠(-1,0) := by
  have p : (run s 34).pos≠(-1,1) := by
    refine Boom.above (i:=33) (Boom.even a.reach.chart (by decide)) ?_ x
    intro h
    have u := c 33 (by decide)
    rw [h] at u;exact absurd u (by decide)
  apply Boom.blocked (i:=33) (x:=-1) (y:=-1) (Boom.even a.reach.chart (by decide))
    (by rw [show (-1:Int)+2=1 by decide];exact p)
    (by rw [show (-1:Int)+1=0 by decide];exact a.reach.down33)
  intro h
  refine (Spar.carry (k:=28) (by decide) h ?_).trans
    ((a.reach.guard.pass.protect (by decide)).trans a.reach.chart.b)
  intro i l m y
  have v := Mast.equal (y.trans h.symm)
  rw [show i=30 by omega] at y;exact Halyard.low30 a y

theorem dark33 (a : Panel s) (c : Quiet s) (x : (run s 20).board (-4,0)=true)
    (z : Latch s) : (run s 33).pos=(-2,1) := by
  have b : (run s 28).board (-2,1)=true :=
    ((Spar.black a.frame x).protect (by decide)).trans a.frame.d
  apply Classical.byContradiction
  intro y
  refine Reeve.forbid (i:=35) (Boom.even a.reach.chart (by decide))
    (ledge a c) (side35 a c y) b (by decide) ?_ z.high z.pass
  intro j l m e
  have v := Mast.equal (e.trans (Spar.prior (i:=41) z.high).symm)
  rcases (show j=29 ∨ j=33 by omega) with rfl|rfl
  · exact a.reach.limit (by decide) (by decide) e
  exact y e

#print axioms side35
#print axioms dark33
end LangtonsAnt.Pigment.Bowline
