import BoomExtent
import BoomBlock

/-!
# Two blocked approaches in each outer corridor

The same elementary test is applied twice on each side.
The final alternatives at time 35 now have specified colors.
-/
namespace LangtonsAnt.Pigment.Boom
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem Extent.up29 (a : Extent s) : (run s 29).pos≠(-4,3) := by
  have w : (run s 28).pos≠(-4,4) := by
    intro h
    have v := a.low28
    rw [h] at v;exact absurd v (by decide)
  exact blocked (i:=27) (x:=-4) (y:=2) (even a.chart (by decide)) w a.west
    (fun _ => (a.guard.pass.protect (by decide)).trans a.chart.d)

theorem Extent.up31 (a : Extent s) : (run s 31).pos≠(-3,2) := by
  have v : (run s 30).pos≠(-3,3) :=
    above (i:=29) (even a.chart (by decide)) (a.limit (by decide) (by decide)) a.up29
  exact blocked (i:=29) (x:=-3) (y:=1) (even a.chart (by decide))
    v (a.limit (by decide) (by decide)) a.mid

theorem Extent.down31 (a : Extent s) : (run s 31).pos≠(-1,0) := by
  apply blocked (i:=29) (x:=-1) (y:=-1) (even a.chart (by decide))
    (a.limit (by decide) (by decide)) (a.limit (by decide) (by decide))
  intro h
  exact (Spar.carry (k:=28) (by decide) h (by intro j l m;omega)).trans
    ((a.guard.pass.protect (by decide)).trans a.chart.b)

theorem Extent.down33 (a : Extent s) : (run s 33).pos≠(0,-1) := by
  have v : (run s 32).pos≠(0,0) :=
    above (i:=31) (even a.chart (by decide)) (a.limit (by decide) (by decide)) a.down31
  apply blocked (i:=31) (x:=0) (y:=-2) (even a.chart (by decide))
    (by rw [show (-2:Int)+2=0 by decide];exact v) (a.limit (by decide) (by decide))
  intro h
  refine (Spar.carry (k:=28) (by decide) h ?_).trans a.base
  intro j l m
  rw [show j=28 by omega]
  exact a.limit (by decide) (by decide)

#print axioms Extent.up29
#print axioms Extent.up31
#print axioms Extent.down31
#print axioms Extent.down33
end LangtonsAnt.Pigment.Boom
