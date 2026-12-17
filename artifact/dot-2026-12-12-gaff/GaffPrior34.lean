import GaffPitch

/-!
# The obstructed ascent if the index-28 contact occurred

A turn north at (−3,1) at index 34 needs a black cell.
The four-update return clock and the step-30 west pin
preclude any intervening touch that could make it black.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem Panel.white34 (a : Panel s) (x : Pin s 28 (-4,2) .east) (h : (run s 34).pos=(-3,1)) :
    (run s 34).board (-3,1)=false := by
  have d := a.dark20 x
  have p : Pin s 21 (-4,-1) .south := a.frame.p.next d
  refine (Spar.carry (k:=20) (by decide) h ?_).trans a.frame.a
  intro i l m y
  have r := Mast.equal (y.trans h.symm)
  rcases (show i=22 ∨ i=26 ∨ i=30 by omega) with rfl|rfl|rfl
  · have k := Tern.climb (run s 21) 1
    rw [←run_add,show 21+1=22 by rfl,p.atP,p.face,show tax .south=0 by rfl,y] at k
    have u := Boom.bit (run s 22).dir
    simp only at k;omega
  · exact Boom.avoid a.frame d (Boom.even a.reach.chart (by decide)) y
  rw [(a.return30 x).atP] at y;exact absurd y (by decide)

theorem Panel.over34 (a : Panel s) (c : Quiet s) : (run s 34).pos≠(-3,3) := by
  refine Boom.above (i:=33) (x:=-3) (y:=3) (Boom.even a.reach.chart (by decide))
    ?_ (a.bar33 c)
  intro h
  have y := c 33 (by decide)
  rw [h] at y;exact absurd y (by decide)

theorem Panel.skew35 (a : Panel s) (c : Quiet s) (x : Pin s 28 (-4,2) .east) :
    (run s 35).pos≠(-3,2) := by
  refine Boom.blocked (i:=33) (x:=-3) (y:=1) (Boom.even a.reach.chart (by decide))
    (a.over34 c) ?_ (a.white34 x)
  intro h
  have y := Davit.west (i:=33) (a.return30 x) (by decide)
  rw [h] at y;exact absurd y (by decide)

#print axioms Panel.white34
#print axioms Panel.over34
#print axioms Panel.skew35
end LangtonsAnt.Pigment.Gaff
