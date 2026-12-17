import GaffPanel
import BoomGates

/-!
# The exposed upper approach beyond the old sweep

A visit to (−5,3) at 30 is possible only from the west. It
would read white and turn down. A later blocked-approach
argument also needs the direction at that very update.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

def Quiet (s : State) := ∀ i, i<40 → weight (run s i).pos≤0

theorem Panel.height (a : Panel s) (l : 23≤i) : 2*(run s i).pos.2+23≤i :=
  (Yoke.descend a.reach.chart a.frame.up a.frame.a).limit l

theorem Panel.wing (a : Panel s) (p : (run s 30).pos=(-5,3)) :
    (run s 30).board (-5,3)=false := by
  refine (Spar.carry (k:=20) (by decide) p ?_).trans a.up
  intro i b l h
  by_cases x : 23≤i
  · have y := a.height x
    rw [h] at y;simp only at y;omega
  have w := Tern.climb (run s 20) (i-20)
  rw [←run_add,show 20+(i-20)=i by omega,h,a.frame.p.atP,a.frame.p.face,
    show tax .west=1 by rfl] at w
  have v := Boom.bit (run s i).dir
  simp only at w;omega

theorem Panel.tip (a : Panel s) : (run s 31).pos≠(-5,4) := by
  apply Boom.blocked (i:=29) (x:=-5) (y:=3) (Boom.even a.reach.chart (by decide))
    _ (by rw [show (-5:Int)+1= -4 by decide];exact a.reach.up29) a.wing
  intro h
  have b := a.height (i:=30) (by decide)
  rw [h] at b;exact absurd b (by decide)

theorem Panel.left (a : Panel s) (c : Quiet s) : (run s 32).pos≠(-4,4) := by
  refine Boom.above (i:=31) (x:=-4) (y:=4) (Boom.even a.reach.chart (by decide))
    ?_ a.tip
  intro h
  have b := c 31 (by decide)
  rw [h] at b;exact absurd b (by decide)

#print axioms Panel.height
#print axioms Panel.wing
#print axioms Panel.tip
#print axioms Panel.left
end LangtonsAnt.Pigment.Gaff
