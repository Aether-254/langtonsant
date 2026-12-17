import WakeRoster

/-!
# Transport of the four western whites

All four bits can be carried together whenever the current
query lies east of their columns or below their row.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

structure Pale (s : State) (i : Nat) : Prop where
  d : (run s i).board (-5,0)=false
  e : (run s i).board (-5,1)=false
  g : (run s i).board (-5,2)=false
  h : (run s i).board (-4,2)=false

theorem Pale.keep (b : Pale s i) (u : Pin s i p d)
    (x : -4≤p.1) (y : p.2≤1) : Pale s (i+1) := by
  refine ⟨u.keep b.d ?_,u.keep b.e ?_,u.keep b.g ?_,u.keep b.h ?_⟩ <;>
    intro e <;> subst p <;> simp only at x y <;> omega

#print axioms Pale.keep
end LangtonsAnt.Pigment.Gaff
