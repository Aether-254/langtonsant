import BowlineMorning
import MastRush

/-!
# The final climb leaves too little time to return

From the black read at 33 the path rises through a pair
of white western entries. The resulting height loss needed
through 40 exceeds the vertical budget.
-/
namespace LangtonsAnt.Pigment.Bowline
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)

theorem rise (a : Panel s) (x : (run s 20).board (-4,0)=true)
    (p : (run s 33).pos=(-2,1)) : Pin s 37 (-4,3) .north := by
  obtain ⟨h,y,_⟩ := Reeve.lift (i:=31) (x:=-2) (y:=0) (Boom.even a.reach.chart (by decide))
    (Reeve.upper a.reach)
    (by rw [show (-2:Int)+1= -1 by decide];exact a.reach.down31) p
  have u : (run s 33).board (-2,1)=true := by
    refine (Spar.carry (k:=28) (by decide) p ?_).trans
      (((Spar.black a.frame x).protect (by decide)).trans a.frame.d)
    intro i l m
    exact a.reach.limit l (.inr ⟨by omega,by omega⟩)
  have q : Pin s 34 (-3,1) .west := h.next u
  have v : Pin s 35 (-3,2) .north := q.next (bright34 a x y q.atP)
  have w : Pin s 36 (-4,2) .west := v.next (a.shadow35 v.atP)
  exact w.next (bright36 a y w.atP)

theorem dark (a : Panel s) (c : Quiet s) (x : (run s 20).board (-4,0)=true)
    (z : Latch s) : False := by
  have p := rise a x (dark33 a c x z)
  have h := Mast.fall (run s 37) 3
  rw [←run_add,show 37+3=40 by rfl,p.atP,p.face,z.low.atP,z.low.face] at h
  exact absurd h (by decide)

#print axioms rise
#print axioms dark
end LangtonsAnt.Pigment.Bowline
