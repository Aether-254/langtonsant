import BoomArc

/-!
# The 29-step extent and propagated coordinate exclusions

Everything below is stated as a local receipt. The link to
the original first records, including the low launch bit,
is separate.
-/
namespace LangtonsAnt.Pigment.Boom
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

structure Extent (s : State) : Prop where
  chart : Spar.Chart s
  guard : Spar.Guard s
  arc : Arc s
  low26 : (run s 26).pos.2≤1
  low28 : (run s 28).pos.2≤2
  mid : (run s 30).pos=(-3,1) → (run s 30).board (-3,1)=false
  base : (run s 28).board (0,-2)=false

theorem Extent.trace (a : Extent s) : Tern.Trace s 29 := by
  intro i l h
  by_cases b : i<27
  · exact a.guard.trace a.chart i b h
  by_cases e : i=27
  · have x := a.guard.pass i (by omega) (by omega)
    have y := Tern.climb (run s 20) (i-20)
    rw [←run_add,show 20+(i-20)=i by omega,a.chart.start.atP,a.chart.start.face,
      show tax .west=1 by rfl] at y
    have z := bit (run s i).dir
    simp only at y
    unfold Spar.Zone at x
    unfold weight at h
    omega
  rw [show i=28 by omega] at h
  have u := a.arc.east 28 (by decide)
  have v := a.arc.split 28 (by decide)
  have m := a.low28
  unfold weight at h
  omega

theorem Extent.limit (a : Extent s) (l : 28≤i)
    (m : (i:Int)<2*x+32 ∨ ((i:Int)<2*x+36 ∧ (i:Int)<2*y+31)) :
    (run s i).pos≠(x,y) := by
  intro h
  have p := a.arc.east i l
  have q := a.arc.split i l
  rw [h] at p q
  simp only at p q
  omega

theorem Extent.west (a : Extent s) : (run s 27).pos≠(-3,2) := by
  have b := a.guard.pass 27 (by decide) (by decide)
  intro h;rw [h] at b;exact absurd b (by decide)

#print axioms Extent.trace
#print axioms Extent.limit
#print axioms Extent.west
end LangtonsAnt.Pigment.Boom
