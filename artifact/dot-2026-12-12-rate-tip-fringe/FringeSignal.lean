import FringeContinue

/-!
# Converting perpetual trails back to departure records, with no saturation delay
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

variable {r : View} {m n T t : Nat} {X Y : Int} {s : State}

theorem restore (h : ∀ a, Trail m false s X Y a)
    (he : run r.s T=s) (hf : Frame r T m X Y) :
    (∀ j, j+1<delay m → ¬r.front (T+j)) ∧ Train r (T+2*m) (delay m) := by
  have hb (i : Nat) : r.front (T+delay m*i+2*m) ∧
      ∀ j, j+1<delay m → ¬r.front (T+delay m*i+j) := by
    have e : Copies r T (delay m*(i+1)) s 0 0 := by
      intro j _
      rw [run_add,he,Int.sub_zero,Int.sub_zero]
    exact Copies.restore (h _) e (by simpa only [Int.sub_zero] using hf) i (Nat.lt_succ_self _)
  refine ⟨(hb 0).2,?_⟩
  have hg (a : Nat) : r.Gaps (T+2*m) (delay m) a := by
    constructor
    · intro i _
      rw [Nat.add_right_comm]
      exact (hb i).1
    intro i _ j hj
    rw [show T+2*m+delay m*i+1=T+delay m*(i+1) by
      rw [Nat.mul_succ]
      have : delay m=2*m+1 := rfl
      omega]
    exact (hb (i+1)).2 j hj
  intro i
  have hq : 0<delay m := Nat.succ_pos _
  exact matching (hg i) hq (Nat.le_mul_of_pos_left _ hq)

def Locks (r : View) (t m n : Nat) : Prop :=
  Train r t (delay m) ∧
    ∃ j k : Nat, 0<k ∧ k≤slots m ∧ j+2*k<n ∧
      ∃ w : Point, w.1.natAbs=k ∧ w.2.natAbs=k ∧
        HighwayFrom r.s (t+delay m*j+1) (ticks m k) w

theorem prepend (p : r.Gaps t (delay m) (n+1))
    (h : Train r (t+delay m) (delay m)) : Train r t (delay m) := by
  intro i
  by_cases hi : i<delay m
  · exact matching p (Nat.succ_pos _) (by rw [Nat.mul_succ];omega)
  have he := h (i-delay m)
  have hm : i%delay m=(i-delay m)%delay m := by
    rw [←Nat.add_mod_left (delay m) (i-delay m),Nat.add_sub_of_le (by omega)]
  rw [Nat.add_assoc,Nat.add_sub_of_le (by omega)] at he
  rwa [hm]

theorem Locks.back (h : Locks r (t+delay m) m n) (p : r.Gaps t (delay m) (n+1)) :
    Locks r t m (n+1) := by
  obtain ⟨ha,j,k,hk,hb,hj,w,hx,hy,hh⟩ := h
  refine ⟨prepend p ha,j+1,k,hk,hb,by omega,w,hx,hy,?_⟩
  rw [Nat.mul_succ,show t+(delay m*j+delay m)=t+delay m+delay m*j by omega]
  exact hh

theorem Locks.more (h : Locks r t m n) : Locks r t m (n+1) := by
  obtain ⟨ha,j,k,hk,hb,hj,w,hx,hy,hh⟩ := h
  exact ⟨ha,j,k,hk,hb,by omega,w,hx,hy,hh⟩

theorem Locks.unyaw (h : Locks r.yaw t m n) : Locks r t m n := by
  obtain ⟨ha,j,k,hk,hb,hj,w,hx,hy,hh⟩ := h
  change HighwayFrom (rotateState .east r.s) _ _ _ at hh
  have hr := hh.rotate (inverseRotation .east)
  rw [rotateState_inverse] at hr
  exact ⟨fun i => (r.yaw_front _).symm.trans (ha i),
    j,k,hk,hb,hj,_,by simp [inverseRotation,rotatePoint,hy],hx,hr⟩

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.restore
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.prepend
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Locks.back
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Locks.more
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Locks.unyaw
