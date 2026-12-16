import ReeveLoop
import BoomGates

/-!
# A 31-position contact roster and the black-side obstruction

Only (−3,3) could touch height zero at index 30. Both of its
horizontal predecessors are excluded. At index 32 the corresponding
upper approach is blocked, allowing the same central-loop test as
at 24 without assuming anything about the heading at the corner.
-/
namespace LangtonsAnt.Pigment.Reeve
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem trace (a : Boom.Extent s) : Tern.Trace s 31 := by
  intro i l h
  by_cases b : i<29
  · exact a.trace i b h
  have p := a.arc.east i (by omega)
  have q := a.arc.split i (by omega)
  have c := Tern.climb (run s 28) (i-28)
  rw [←run_add,show 28+(i-28)=i by omega] at c
  have m := a.low28
  have u := Boom.bit (run s 28).dir
  have v := Boom.bit (run s i).dir
  unfold weight at h
  have k : (run s i).pos=(-3,3) := by apply Prod.ext <;> simp only <;> omega
  have l₁ : i=30 := by omega
  rw [l₁] at k
  exact False.elim (Boom.above (i:=29) (x:=-3) (y:=3) (Boom.even a.chart (by decide))
    (a.limit (by decide) (by decide)) (by rw [show (-3:Int)-1= -4 by decide];exact a.up29) k)

theorem upper (a : Boom.Extent s) : (run s 32).pos≠(-2,2) :=
  Boom.above (i:=31) (x:=-2) (y:=2) (Boom.even a.chart (by decide))
    (a.limit (by decide) (by decide)) a.up31

theorem black (a : Boom.Extent s) (b : (run s 28).board (-2,1)=true)
    (x : Pin s 38 (-1,1) .east) (w : (run s 37).board (-2,1)=false) : False := by
  refine forbid (i:=31) (k:=28) (Boom.even a.chart (by decide)) (upper a) a.down31 b
    (by decide) ?_ x w
  intro j l m
  exact a.limit l (by omega)

#print axioms trace
#print axioms upper
#print axioms black
end LangtonsAnt.Pigment.Reeve
