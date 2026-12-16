import TipAlign

/-!
# The original train needs no width hypothesis
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

variable {v : View} {m t n r : Nat}

private theorem gain {q : Nat} (ho : q%2=1) (p : v.Gaps t q (n+2)) :
    v.spanX t+1≤v.spanX (t+q+q) := by
  by_cases hd : (v.facing t).horizontal=true
  · rw [←v.progress_step p.first hd];apply View.span_mono;omega
  have he : (v.facing (t+q)).horizontal=true := by
    rw [v.odd_shift t ho,Bool.eq_false_iff.mpr hd];rfl
  have h₀ := v.span_mono (show t≤t+q by omega)
  have h₁ := v.span_mono (show t+q+1≤t+q+q by omega)
  have h₂ := v.progress_step p.tail.first he
  omega

theorem warm (hm : 0<m) (hn : 2*cap m≤n) (hl : v.Legit)
    (hx : delay m≤v.spanX t+r) (hy : delay m≤v.yaw.spanX t+r)
    (p : v.Gaps t (delay m) (2*r+(n+2))) : Either m v (t+delay m*(2*r)) := by
  induction r generalizing t with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add] at p
    rw [Nat.mul_zero,Nat.add_zero]
    exact broad hm hn hl ⟨hx,hy⟩ p
  | succ r ih =>
    rw [show 2*(r+1)+(n+2)=(2*r+(n+2))+2 by omega] at p
    have hw : delay m%2=1 := by unfold delay;omega
    have hx' := gain hw p
    have hy' := gain hw p.yaw
    rw [Nat.mul_succ,Nat.mul_add,Nat.mul_two,
      show t+(delay m*(2*r)+(delay m+delay m))=t+delay m+delay m+delay m*(2*r) by omega]
    exact ih (t:=t+delay m+delay m) (by omega) (by omega) p.tail.tail

/-- Number of full gaps sufficient to force a genuine translating
trajectory. The observation begins at a mark and includes both endpoints. -/
def span (m : Nat) := 2*delay m + (2*cap m+2)

def Drifts (m : Nat) (s : State) (t : Nat) : Prop :=
  ∃ j k : Nat, 0<k ∧ k≤cap m ∧ j+2*k<span m ∧
    ∃ w : Point, w.1.natAbs=k ∧ w.2.natAbs=k ∧
      HighwayFrom s (t+delay m*j+1) (delay m*(2*k)) w

private theorem Witness.drifts {s : State} {d : Nat}
    (h : Witness m s (t+delay m*d)) (hd : d≤2*delay m+1) : Drifts m s t := by
  obtain ⟨i,k,hk,hi,w,hx,hy,hg⟩ := h
  refine ⟨d+2*i,k,hk,by omega,by unfold span;omega,w,hx,hy,?_⟩
  rw [Nat.mul_add,show t+(delay m*d+delay m*(2*i))+1=t+delay m*d+1+ticks m i by
     unfold ticks;omega]
  exact hg

theorem forced (hm : 0<m) (hl : v.Legit) (hn : 2*cap m≤n)
    (p : v.Gaps t (delay m) (2*delay m+(n+2))) : Drifts m v.s t := by
  rcases warm hm hn hl (by omega) (by omega) p with h|h
  · exact h.drifts (by omega)
  rw [show t+delay m*(2*delay m)+delay m=t+delay m*(2*delay m+1) by
    rw [Nat.mul_succ,Nat.add_assoc]] at h
  exact h.drifts (by omega)

theorem translated (hm : 0<m) (hl : v.Legit) (p : v.Gaps t (delay m) (span m)) :
    Drifts m v.s t := forced hm hl (Nat.le_refl _) p

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.warm
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.forced
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.translated
