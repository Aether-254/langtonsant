import CornerTrail

/-!
# Optimal travel envelope and boundary lag restrictions
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner

variable {m i : Nat} {s : State} {b : Bool} {X Y : Int}

private theorem first_half (s : State) (hi : s.dir.horizontal=true) (j : Nat) :
    s.pos.1-↑(j/2)≤(run s j).pos.1 ∧ (run s j).pos.1≤s.pos.1+↑(j/2) := by
  have hm := paired_travel s 0 (j/2)
  rw [Nat.zero_add,run_zero,hi] at hm
  dsimp only at hm
  have he : (run s j).pos.1=(run s (2*(j/2))).pos.1 := by
    by_cases hh : j=2*(j/2)
    · exact congrArg (fun i => (run s i).pos.1) hh
    have hz : j=2*(j/2)+1 := by omega
    have keep (z : State) (h : z.dir.horizontal=true) : (step z).pos.1=z.pos.1 := by
      cases he : z.dir <;> cases hb : z.board z.pos <;>
        simp [step,he,hb,turn,move,Direction.right,Direction.left,Direction.horizontal] at h ⊢
    exact (congrArg (fun i => (run s i).pos.1) hz).trans (keep _ hm.1)
  rw [he];exact ⟨hm.2.1,hm.2.2.1⟩

def u (X : Int) (p : Point) := X-p.1

def v (Y : Int) (p : Point) := p.2-Y

/-- The current coordinates relative to the corner. During eastern
intervals u travels away from zero while v must reach −1; vice versa
during southern ones. -/
theorem Interval.cone (h : Interval m b s X Y) (hi : i<delay m) :
    let p := (run s i).pos
    0≤u X p ∧ 0≤v Y p ∧
      (if b then u X p≤↑((delay m-1-i)/2) ∧ v Y p≤↑(i/2)
       else u X p≤↑(i/2) ∧ v Y p≤↑((delay m-1-i)/2)) := by
  obtain ⟨hx,hy⟩ := h.inside i hi
  dsimp only [u,v]
  refine ⟨by omega,by omega,?_⟩
  have ha := h.onEdge
  have hd := h.heading
  have he := h.after.onEdge
  cases b
  · have hp := first_half s (by rw [hd];rfl) i
    have ht := travel (rotateState .east s) (Nat.le_of_lt hi)
    rw [rotate_run,rotate_run] at ht
    simp only [rotateState,rotatePoint,nextY,Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
      at ha he ht ⊢
    omega
  have hp := first_half (rotateState .east s) (by
    change (s.dir.right).horizontal=true
    rw [hd];rfl) i
  rw [rotate_run] at hp
  have ht := travel s (Nat.le_of_lt hi)
  simp only [rotateState,rotatePoint,nextX,Bool.not_true,Bool.false_eq_true,ite_true,ite_false]
      at ha he hp ⊢
  omega

theorem Interval.depth (h : Interval m b s X Y) (hi : i<delay m) :
    u X (run s i).pos + v Y (run s i).pos≤↑m := by
  have hg := h.cone hi
  dsimp only [delay] at hg
  unfold delay at hi
  split at hg <;> omega

def launchPoint (b : Bool) (X Y : Int) (d : Nat) : Point :=
  if b then (X-d,Y) else (X,Y+d)

def allowed (m : Nat) (b : Bool) (d : Nat) : Prop :=
  d%2=m%2 ∧ if b then d+2≤m else 0<d ∧ d≤m

theorem Interval.lag (h : Interval m b s X Y) (hm : 0<m) :
    ∃ d, allowed m b d ∧ s.pos=launchPoint b X Y d := by
  have h₀ := h.onEdge
  have hd := h.heading
  have hw := h.white s.pos (by cases b <;> simp at h₀ ⊢ <;> omega)
  have h₁ := h.inside 1 (by unfold delay;omega)
  have he := h.after.onEdge
  rw [show delay m=1+2*m by unfold delay;omega] at he
  cases b
  · have hs : (run s 1).pos.2=s.pos.2-1 := by
      change (step s).pos.2=_
      simp [step,hw,hd,face,turn,Direction.right,move]
    have ht := paired_travel (rotateState .east s) 1 m
    dsimp only at ht
    rw [rotate_run,rotate_run] at ht
    simp only [rotateState,rotatePoint,nextY,Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
      at h₀ he ht
    refine ⟨(s.pos.2-Y).toNat,?_,?_⟩
    · simp only [allowed,Bool.false_eq_true,ite_false];omega
    exact Prod.ext h₀ (by simp only [launchPoint,Bool.false_eq_true,ite_false];omega)
  have hs : (run s 1).pos.1=s.pos.1-1 := by
    change (step s).pos.1=_
    simp [step,hw,hd,face,turn,Direction.right,move]
  have ht := paired_travel s 1 m
  have hx := (h.inside 0 (by unfold delay;omega)).1
  rw [run_zero] at hx
  simp only [nextX,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] at h₀ he ht
  refine ⟨(X-s.pos.1).toNat,?_,?_⟩
  · simp only [allowed,ite_true];omega
  exact Prod.ext (by simp only [launchPoint,ite_true];omega) h₀

end LangtonsAnt.FinitePassage.Pulse.Corner

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Interval.cone
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Interval.depth
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Interval.lag
