import PlaneDiagonal
import KiteData

/-!
# Three marks suffice for either oriented diagonal

For the other orientation first read a white origin. In the new
east frame the extra black point is strictly behind the supporting
line of the KITE trajectory; it never affects the continuation.
-/
namespace LangtonsAnt.Pigment.Plane
set_option maxHeartbeats 820000

theorem plus_road : EventuallyStandard Kite.starter.toState := by
  obtain ⟨u,d,_,p⟩ := Keel.clocked (g:=Kite.starter) (k:=290) (Kite.signal Kite.checked.2.1)
  exact ⟨_,u,d,p⟩

theorem plus_path (j : Nat) : 0≤weight (run Kite.starter.toState j).pos :=
  Kite.protected_run Kite.checked.1 Kite.checked.2.1 j

def other : FiniteState := ⟨[(0,-1),(0,-2),(2,-2)],(0,0),.east⟩
def turned := (other.step.rotate .west).translate (-1,0)

theorem ink : turned.black=(-1,0)::Kite.starter.black := rfl

theorem displayed : turned.toState = translate (-1,0) (rotateState .west (step other.toState)) := by
  rw [turned,FiniteState.toState_translate,FiniteState.toState_rotate,FiniteState.toState_step]

theorem same (n : Nat) : Fuse.Same turned.toState Kite.starter.toState n := by
  apply (Fuse.cylinder (s:=turned.toState) (t:=Kite.starter.toState) rfl rfl).mpr
  intro j _
  have w := plus_path j
  have q : (run Kite.starter.toState j).pos ≠ (-1,0) := by
    intro h
    rw [h] at w
    change 0≤ (-1:Int)+0 at w
    omega
  apply decide_eq_decide.mpr
  rw [ink,List.mem_cons]
  exact or_iff_right_of_imp (fun e => (q e).elim)

theorem minus_path (j : Nat) :
    0≤(run other.toState j).pos.1 - (run other.toState j).pos.2 := by
  cases j with
  | zero => decide
  | succ j =>
    have p := (Fuse.route (s:=turned.toState) (t:=Kite.starter.toState) rfl rfl (same j)).1
    have w := plus_path j
    rw [←p,displayed,translate_run,rotate_run,Jetty.suffix] at w
    simp only [weight,translate,rotateState,rotatePoint,addPoint] at w
    omega

theorem minus_road : EventuallyStandard other.toState := by
  obtain ⟨T,a⟩ := Strata.standard_trace.mpr plus_road
  apply Strata.standard_trace.mp
  refine ⟨1+T,fun j => ?_⟩
  have h := same (T+j+1) (T+j) (by omega)
  rw [displayed,translate_readColor,rotate_readColor] at h
  rw [show 1+T+j=T+j+1 by omega]
  unfold readColor at h ⊢
  rw [Jetty.suffix] at h
  exact h.trans (a j)

#print axioms plus_road
#print axioms plus_path
#print axioms same
#print axioms minus_path
#print axioms minus_road
end LangtonsAnt.Pigment.Plane
