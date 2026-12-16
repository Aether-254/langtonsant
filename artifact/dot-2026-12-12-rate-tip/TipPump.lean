import TipGuard

/-!
# Controlling the intervening queries and pumping a genuine return
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

def ticks (m i : Nat) := delay m * (2*i)

def snapshot (m : Nat) (s : State) (X Y : Int) (i : Nat) :=
  key m (run s (ticks m i)) (X+i) (Y-i)

variable {m n i k : Nat} {b : Bool} {s : State} {X Y : Int}

theorem ticks_add (m i k : Nat) : ticks m (i+k)=ticks m i+ticks m k := by
  simp only [ticks,Nat.mul_add]

theorem ticks_pos (m : Nat) (hk : 0<k) : 0<ticks m k :=
  Nat.mul_pos (by unfold delay;omega) (Nat.mul_pos (by decide) hk)

theorem shift (p : Trail m false s X Y n) (h : 2*i≤n) :
    Trail m false (run s (ticks m i)) (X+i) (Y-i) (n-2*i) := by
  induction i generalizing s X Y n with
  | zero => simpa only [ticks,Nat.mul_zero,run_zero,Int.natCast_zero,Int.add_zero,
      Int.sub_zero,Nat.sub_zero] using p
  | succ i ih =>
    obtain ⟨u,hu⟩ : ∃ u, n=u+2 := ⟨n-2,by omega⟩
    subst n
    cases p with
    | add _ q =>
      cases q with
      | add _ w =>
        have ht := ih w (by omega)
        rw [←run_add,←run_add,←Nat.add_assoc] at ht
        rw [show ticks m (i+1)=delay m+delay m+ticks m i by
              unfold ticks;rw [Nat.mul_succ,Nat.mul_add,Nat.mul_two];omega,
            show u+2-2*(i+1)=u-2*i by omega]
        simp only [nextX,nextY,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at ht
        rw [show X+↑(i+1)=X+1+↑i by omega,show Y-↑(i+1)=Y-1-↑i by omega]
        exact ht

theorem first (p : Trail m false s X Y n) (h : 0<n) : Interval m false s X Y := by
  cases p with
  | empty => omega
  | add v _ => exact v

theorem query (p : Trail m b s X Y n) (j : Nat) (hj : j<delay m*n) :
    (run s j).pos.2-(run s j).pos.1≤Y-X+m := by
  induction p generalizing j with
  | empty => simp at hj
  | @add b s X Y n h p ih =>
    by_cases he : j<delay m
    · have hv := h.depth he
      unfold u v at hv
      omega
    rw [Nat.mul_succ] at hj
    have hx := ih (j-delay m) (by omega)
    rw [←run_add,Nat.add_sub_of_le (by omega)] at hx
    cases b <;> simp only [nextX,nextY,Bool.false_eq_true,ite_true,ite_false] at hx <;> omega

theorem pump (p : Trail m false s X Y n) (hm : 0<m) (hk : 0<k) (hn : 2*k<n)
    (he : key m s X Y=snapshot m s X Y k) :
    HighwayFrom s 0 (ticks m k) (k,-(k:Int)) := by
  have hr := restart (first p (by omega)) (first (shift p (i:=k) (by omega)) (by omega)) hm he
  have hc : HighwayCertificate (rotateState .east s) (ticks m k) (-↑k,-↑k) (Y-X+m) := by
    refine ⟨ticks_pos m hk,by unfold weight;dsimp only;omega,?_,?_⟩
    · intro j hj
      have hle := Nat.mul_le_mul_left (delay m) (Nat.le_of_lt hn)
      have hu := query p j (Nat.lt_of_lt_of_le hj hle)
      rw [rotate_run]
      change (run s j).pos.2 + -(run s j).pos.1≤_
      omega
    rw [rotate_run]
    rw [show (Y-↑k)-Y= -↑k by omega,show X-(X+↑k)= -↑k by omega,
        show Y-↑k-(X+↑k)+↑m=Y-X+↑m+weight (-↑k,-↑k) by unfold weight;dsimp only;omega] at hr
    exact hr
  have hh := hc.highway.rotate (inverseRotation .east)
  rw [rotateState_inverse] at hh
  simpa only [inverseRotation,rotatePoint,Int.neg_neg] using hh

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.shift
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.query
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.pump
