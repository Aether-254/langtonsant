import FringeRecover

/-!
# A shorter fixed-signal test without initial width or an extra period
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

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

theorem warm (hm : 0<m) (hn : 2*slots m≤n) (hl : v.Legit)
    (hx : delay m≤v.spanX t+r) (hy : delay m≤v.yaw.spanX t+r)
    (p : v.Gaps t (delay m) (2*r+(n+2))) : Locks v t m (2*r+(n+2)) := by
  induction r generalizing t with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add] at p ⊢
    exact broad hm hn hl ⟨hx,hy⟩ p
  | succ r ih =>
    rw [show 2*(r+1)+(n+2)=(2*r+(n+2))+2 by omega] at p ⊢
    have hw : delay m%2=1 := by unfold delay;omega
    have hx' := gain hw p
    have hy' := gain hw p.yaw
    exact ((ih (t:=t+delay m+delay m) (by omega) (by omega) p.tail.tail).back p.tail).back p

/-- Full gaps, beginning at a known marked departure. -/
def reach (m : Nat) := 2*delay m + (2*slots m+2)

theorem slots_saving (m : Nat) : cap m=slots m * 2^m := by
  have ha : area m=area (m-1)+m := by
    cases m with
    | zero => rfl
    | succ m =>
      rw [Nat.succ_sub_one]
      unfold area
      rw [Nat.succ_mul m (m+1+1),Nat.mul_add m (m+1),Nat.mul_one];omega
  unfold cap slots
  rw [ha,Nat.pow_add,Nat.mul_assoc]

theorem physical (hm : 0<m) (hl : v.Legit) (p : v.Gaps t (delay m) (reach m)) :
    Train v t (delay m) ∧
      ∃ j k : Nat, 0<k ∧ k≤slots m ∧ j+2*k<reach m ∧
        ∃ w : Point, w.1.natAbs=k ∧ w.2.natAbs=k ∧
          HighwayFrom v.s (t+delay m*j+1) (delay m*(2*k)) w :=
  warm hm (Nat.le_refl _) hl (by omega) (by omega) p

theorem finite_iff (hm : 0<m) (hl : v.Legit) :
    v.Gaps t (delay m) (reach m) ↔ Train v t (delay m) :=
  ⟨fun p => (physical hm hl p).1,fun h => h.prefix _⟩

def monitor (g : Nat → Bool) (t m : Nat) :=
  compareAt g t (delay m) (delay m*reach m+1) 0

theorem monitor_iff (hm : 0<m) (hl : v.Legit) :
    monitor (marks v) t m=true ↔ Train v t (delay m) := by
  rw [monitor,compareAt_iff]
  constructor
  · intro h
    apply (finite_iff hm hl).mp
    constructor
    · intro i hi
      have hi' := Nat.mul_le_mul_left (delay m) hi
      exact (h _ (Nat.zero_le _) (by omega)).mpr (Nat.mul_mod_right _ _)
    intro i hi j hj he
    have hk := Nat.mul_le_mul_left (delay m) hi
    rw [Nat.mul_succ] at hk
    have hh := (h (delay m*i+(1+j)) (Nat.zero_le _) (by omega)).mp
      (by rw [←Nat.add_assoc,←Nat.add_assoc];exact he)
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)] at hh
    omega
  exact fun h i _ _ => h i

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.warm
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.slots_saving
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.physical
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.finite_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.monitor_iff
