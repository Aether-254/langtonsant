import BowlineShade

/-!
# A second east approach cannot see the black corner

The earlier credit needed for such a contact at index 28
would fall exactly at 24, too near for the observed approach.
This removes a proposed detour through (−3,1) at 30.
-/
namespace LangtonsAnt.Pigment.Bowline
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)

theorem dusk (a : Panel s) (x : (run s 20).board (-4,0)=true)
    (y : Pin s 28 (-4,0) .east) (b : (run s 28).board (-4,0)=true) : False := by
  refine Boom.forbid (i:=22) (k:=21) y b (by decide) (by decide)
    (a.frame.p.toggle x) (Boom.even a.reach.chart (by decide))
    (by rw [show (-4:Int)+1= -3 by decide];exact Boom.duck a.frame x) ?_
  intro h
  have p : Pin s 21 (-4,-1) .south := a.frame.p.next x
  have j := Tern.climb (run s 21) 1
  rw [←run_add,show 21+1=22 by rfl,p.atP,p.face,show tax .south=0 by rfl,h] at j
  have e := Boom.bit (run s 22).dir
  simp only at j;omega

theorem dark30 (a : Panel s) (x : (run s 20).board (-4,0)=true)
    (y : Pin s 32 (-2,0) .east) : (run s 30).pos≠(-3,1) := by
  intro p
  have e := Boom.horizontal (i:=29) p (Boom.even a.reach.chart (by decide))
    (a.reach.limit (by decide) (by decide))
  have k : (run s 28).pos≠(-4,2) := by
    intro h
    exact absurd (p.symm.trans (a.return30 (a.east28 h)).atP) (by decide)
  obtain ⟨_,g,b⟩ := Reeve.lift (i:=27) (x:=-4) (y:=0) (Boom.even a.reach.chart (by decide))
    k (by rw [show (-4:Int)+1= -3 by decide];exact bar27 a x y p) (Spar.prior (i:=29) e)
  exact dusk a x g b

#print axioms dusk
#print axioms dark30
end LangtonsAnt.Pigment.Bowline
