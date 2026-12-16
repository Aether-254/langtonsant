import LumenLift
import LumenHole
import LumenFlags

/-!
# Reduction to one path witness and ten further local tests

The third layer is initially white and does not contain the initial head.
No other part of the initial board is constrained behind that layer.
-/
namespace LangtonsAnt.Pigment.Lumen
open Palette Inlet Bight
open Buoy (place)
set_option maxHeartbeats 790000
variable {f : FiniteState} {r : Direction} {o : Point} {t : Nat}

theorem depth (b : 2*(radius f:Int)+3<Bight.level r o) :
    weight (normalize r o f.toState).pos< -3 ∧
      (normalize r o f.toState).board (-4,1)=false := by
  constructor
  · have u := Inlet.offset r o f.toState 0
    rw [run_zero,run_zero] at u
    have a := Bight.bounded r f.toState.pos
    have l : norm f.toState.pos≤radius f := norm_le (s:=f) (List.mem_cons_self ..)
    omega
  have v := view_bit r o f.toState 0 (-4,1)
  change (normalize r o f.toState).board (-4,1)=f.toState.board (place r o (-4,1)) at v
  rw [v]
  apply decide_eq_false
  intro m
  have q := norm_le (s:=f) (List.mem_cons_of_mem f.pos m)
  have y := Bight.bounded r (place r o (-4,1))
  rw [shifted,show weight (-4,1)= -3 by rfl] at y
  omega

theorem reduce (z : Record f.toState t r o) (b : 2*(radius f:Int)+3<Bight.level r o) :
    Ready f t r o ↔ Seen f.toState t r o ∧ Extras (view r o f.toState t).board := by
  have d : 2*(radius f:Int)+2<Bight.level r o := by omega
  have a := z.arrival d
  have y : Bight.Rear (view r o f.toState t).board ↔ Seen f.toState t r o := by
    rw [view,←normalize_run,a.path,Seen]
    simp only [←Inlet.here]
  rw [Ready,full,y]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  rintro ⟨u,v⟩
  refine ⟨u,v,?_⟩
  obtain ⟨n,q⟩ := Nat.le.dest a.late
  rw [Nat.add_comm] at q
  subst t
  rw [view,←normalize_run] at v ⊢
  obtain ⟨_,_,_,_,_,_,j,k,_,_⟩ := v
  exact ⟨first_lane a (by decide) (by decide),first_lane a (by decide) (by decide),
    first_lane a (by decide) (by decide),hole a (depth b).1 (depth b).2 j k⟩

def Repeated (s : State) :=
  ∀ K : Nat, ∃ t r o, (K:Int)<Bight.level r o ∧ Record s t r o ∧
    Seen s t r o ∧ Extras (view r o s t).board

theorem repeat_iff : Repeated f.toState ↔ Often f.toState := by
  constructor
  · intro a K
    obtain ⟨t,r,o,b,z,h⟩ := a (K+2*radius f+3)
    exact ⟨t,r,o,by omega,z,(reduce z (by omega)).mpr h⟩
  intro a K
  obtain ⟨t,r,o,b,z,h⟩ := a (K+2*radius f+3)
  exact ⟨t,r,o,by omega,z,(reduce z (by omega)).mp h⟩

#print axioms depth
#print axioms reduce
#print axioms repeat_iff
end LangtonsAnt.Pigment.Lumen
