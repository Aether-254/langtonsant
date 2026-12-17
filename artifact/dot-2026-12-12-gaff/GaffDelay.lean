import GaffSweep

/-!
# The next span needs 38 updates

A hypothetical earlier endpoint would have to pivot at
the original point, but the late western excursion lacks the
remaining horizontal travel budget.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem delay (z : Span f r t u o p) (b : profile f.toState t r o 2=2)
    (x : Eight (viewed f.toState t r o)) : t+38≤u := by
  obtain ⟨p,d⟩ := sweep (loop (launch (Wake.light z.first b).1 x))
  apply Nat.le_of_not_gt
  intro l
  have g := Yard.wait_for z (d.delay z.first.first)
  have h := Wake.at_origin z d (by omega)
  have v := Wake.travel (run (viewed f.toState t r o) 24) (u-2-(t+24))
  have a : (run (run (viewed f.toState t r o) 24) (u-2-(t+24))).pos=(0,0) := by
    rw [viewed,←run_add,←run_add,show t+(24+(u-2-(t+24)))=u-2 by omega,←Inlet.here]
    rw [h,Inlet.zero]
  rw [a,p.atP,p.face,show tax .west=1 by rfl] at v
  have w := Boom.bit (run (run (viewed f.toState t r o) 24) (u-2-(t+24))).dir
  simp only at v;omega

#print axioms delay
end LangtonsAnt.Pigment.Gaff
