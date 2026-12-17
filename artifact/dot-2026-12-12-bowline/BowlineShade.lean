import BowlineDark
import ReeveReach

/-!
# The black corner and an incompatible south descent

A vertical contact at index 27 must come from below and
turn west. This uses up the very color needed four updates
later for the closing turn into (−2,0).
-/
namespace LangtonsAnt.Pigment.Bowline
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)

theorem pin32 (a : Panel s) (x : (run s 33).pos=(-2,1)) :
    Pin s 32 (-2,0) .east := by
  exact (Reeve.lift (i:=31) (x:=-2) (y:=0) (Boom.even a.reach.chart (by decide))
    (Reeve.upper a.reach)
    (by rw [show (-2:Int)+1= -1 by decide];exact a.reach.down31) x).2.1

theorem bar27 (a : Panel s) (x : (run s 20).board (-4,0)=true)
    (y : Pin s 32 (-2,0) .east) (u : (run s 30).pos=(-3,1)) :
    (run s 27).pos≠(-3,0) := by
  intro p
  have z : (run s 25).pos≠(-2,-1) := by
    intro m
    have b := (Spar.black a.frame x 25 (by decide) (by decide)).1
    rw [m] at b;exact absurd b (by decide)
  have v := Boom.avoid a.frame x (Boom.even a.reach.chart (by decide))
  have r := (Reeve.lift (i:=25) (x:=-3) (y:=-1) (Boom.even a.reach.chart (by decide))
    (by rw [show (-1:Int)+2=1 by decide];exact v)
    (by rw [show (-3:Int)+1= -2 by decide];exact z)
    (by rw [show (-1:Int)+1=0 by decide];exact p)).1
  rw [show (-1:Int)+1=0 by decide] at r
  cases b : (run s 27).board (-3,0) with
  | false =>
    have j : Pin s 28 (-2,0) .east := r.next b
    exact a.reach.limit (by decide) (by decide) j.atP
  | true =>
    have w : (run s 31).board (-3,0)=false :=
      (Spar.carry (k:=28) (by decide) (Spar.prior (i:=31) y)
        (by intro i l m;omega)).trans (r.toggle b)
    exact absurd (u.symm.trans (Spar.lower (i:=30) y w).1) (by decide)

#print axioms pin32
#print axioms bar27
end LangtonsAnt.Pigment.Bowline
