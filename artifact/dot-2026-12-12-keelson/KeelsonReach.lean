import TernShadow
import WakeRoster

/-!
# Horizontal delay for a return to the source diagonal

Any such contact is in the original or a western column,
or has waited at least D plus twice its displacement. All
coordinates are relative to the initial east-facing visit.
-/
namespace LangtonsAnt.Pigment.Keelson
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v D : Nat} {x y : Int}

def Reach (s : State) (D : Nat) :=
  ∀ i, weight (run s i).pos=0 →
    (run s i).pos.1≤0 ∨ 2*(run s i).pos.1+(D:Int)≤i

theorem travel (h : Pin s k q .west) (b : 2*q.1+(D:Int)≤k) (m : k≤i) :
    2*(run s i).pos.1+(D:Int)≤i := by
  have w := Wake.travel (run s k) (i-k)
  rw [←run_add,show k+(i-k)=i by omega,h.atP,h.face,show tax .west=1 by rfl] at w
  have x : tax (run s i).dir≤1 := by unfold tax;split <;> omega
  omega

theorem ready (h : Pin s k q .west) (b : 2*q.1+(D:Int)≤k) (a : Tern.Trace s k) :
    Reach s D := by
  intro i g
  by_cases l : k≤i
  · exact .inr (travel h b l)
  have v := a i (by omega) g
  left
  rcases v with x|x|x <;> rw [x] <;> decide

theorem sweep (a : Sweep s) : Reach s 20 :=
  ready (Yard.corner a).1 (by decide) (fun i l => Tern.mark a i (by omega))

#print axioms travel
#print axioms ready
#print axioms sweep
end LangtonsAnt.Pigment.Keelson
