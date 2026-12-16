import TernCredit

/-!
# Combining the trace and distance certificates

Being at a remote site only obstructs pivots queried *after*
the indicated time k. The delay premise and the non-positive
height of the pin justify this chronology, including k=28.
-/
namespace LangtonsAnt.Pigment.Tern
open Inlet Tack
set_option maxHeartbeats 790000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {t u k : Nat}

structure Retreat (s : State) : Prop where
  trace : Trace s 26
  remote : ∃ k q d, k≤28 ∧ weight q≤0 ∧ Pin s k q d ∧ Far k q d

theorem found (a : Trace s 26) (x : Pin s k q d)
    (b : k≤28) (w : weight q≤0) (h : Far k q d) : Retreat s :=
  ⟨a,k,q,d,b,w,x,h⟩

theorem Retreat.bound (z : Span f r t u o p)
    (a : Retreat (viewed f.toState t r o)) (l : Yard.Delay (viewed f.toState t r o) 28) :
    t+34≤u := by
  obtain ⟨b,k,q,d,h,w,x,far⟩ := a
  have g : Yard.Delay (viewed f.toState t r o) k := fun i y => l i (by omega)
  have y := Yard.wait_for z (g.walk (k:=k+2) x.atP (by omega))
  apply Nat.le_of_not_gt
  intro c
  obtain ⟨i,v,j,n,m⟩ := Wake.credit z
  have e := Inlet.offset r o f.toState i
  have pmark := b (i-t) (by omega)
  rw [viewed,←run_add,show t+(i-t)=i by omega] at pmark
  have qmark := pmark (by omega)
  have qpos := Buoy.place_inj ((Inlet.position r o f.toState i).symm.trans
    (m.trans (Inlet.position r o f.toState (u-2))))
  rw [qpos] at qmark
  apply far.miss x (j:=u-2-t) (by omega) (by omega)
  rwa [viewed,←run_add,show t+(u-2-t)=u-2 by omega]

#print axioms found
#print axioms Retreat.bound
end LangtonsAnt.Pigment.Tern
