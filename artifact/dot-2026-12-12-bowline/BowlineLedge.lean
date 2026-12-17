import GaffMirror

/-!
# No high approach at index 36

A point on the old diagonal at (−2,2) cannot be reached
through (−3,2). That intermediate point can be reached only
from below, and its black read turns the ant away.
-/
namespace LangtonsAnt.Pigment.Bowline
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)

theorem ledge (a : Panel s) (c : Quiet s) : (run s 36).pos≠(-2,2) := by
  intro h
  have y : (run s 35).pos≠(-1,2) := by
    intro p
    have b := c 35 (by decide)
    rw [p] at b;exact absurd b (by decide)
  have e := Boom.horizontal (i:=35) h (Boom.even a.reach.chart (by decide))
      (by rw [show (-2:Int)+1= -1 by decide];exact y)
  have m : (run s 35).pos=(-3,2) := Spar.prior (i:=35) e
  have g : Pin s 36 (-4,2) .west := (a.north35 c m).1.next (a.shadow35 m)
  exact absurd (g.face.symm.trans e.face) (by decide)

theorem upper38 (a : Panel s) (c : Quiet s) (p : (run s 41).pos=(-2,1))
    (w : (run s 41).board (-2,1)=false) : (run s 38).pos≠(-1,1) := by
  intro h
  have y : (run s 37).pos≠(0,1) := by
    intro v
    have b := c 37 (by decide)
    rw [v] at b;exact absurd b (by decide)
  have e := Boom.horizontal (i:=37) h (Boom.even a.reach.chart (by decide))
      (by rw [show (-1:Int)+1=0 by decide];exact y)
  have b := (Boom.rise (i:=36) e (ledge a c)).1
  have z : Pin s 37 (-2,1) .north := ⟨Spar.prior (i:=37) e,(Spar.lower (i:=36) e b).2⟩
  have m : (run s 41).board (-2,1)=true :=
    (Spar.carry (k:=38) (by decide) p (by intro i l n;omega)).trans (z.toggle b)
  exact Bool.noConfusion (w.symm.trans m)

#print axioms ledge
#print axioms upper38
end LangtonsAnt.Pigment.Bowline
