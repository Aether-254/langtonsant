import SpritBase
import SpritPair
import BoomExtent
import YokeLow

/-!
# The full 29-step extent after eighteen updates

The forced south departure at index 28 leaves no time for
the candidate cell (−3,1) at index 30.
-/
namespace LangtonsAnt.Pigment.Sprit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem drop (a : Frame s) : Pin s 29 (-4,-1) .south :=
  (loop a).2.1.next (loop a).2.2

theorem mid (a : Frame s) : (run s 30).pos≠(-3,1) := by
  have k := Tern.climb (run s 29) 1
  rw [←run_add,show 29+1=30 by rfl,(drop a).atP,(drop a).face,show tax .south=0 by rfl] at k
  have u : 0≤tax (run s 30).dir := by unfold tax;split <;> omega
  intro y;rw [y] at k;simp only at k;omega

theorem extent (z : Span f r t u o p) (l : u=t+18) : Boom.Extent (viewed f.toState u r p) := by
  have a := receipt z l
  have b := (loop a).1
  have c := Spar.receipt z (by omega)
  have x := Yoke.descend c a.up a.a
  refine ⟨c,b,Boom.arc c b (away a c),?_,?_,fun j => False.elim (mid a j),
    (b.pass.protect (by decide)).trans (base z l)⟩
  · have y := x.limit (i:=26) (by decide);omega
  have y := x.limit (i:=28) (by decide);omega

#print axioms drop
#print axioms mid
#print axioms extent
end LangtonsAnt.Pigment.Sprit
