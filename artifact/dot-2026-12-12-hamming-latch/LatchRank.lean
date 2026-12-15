import ContactBlock

/-!
# Discovery clocks parameterized by the finite-occupation radius

A positive radius r with a certified uniform hit count supplies the
base of a recurrence: d(0)=...=d(r)=1 and
d(j+r+1)=d(j+r)+d(j). All subsequent counting arguments work with
any such certificate. Neither board needs finite support.
-/
namespace LangtonsAnt.Hamming.Latch

structure Base where
  radius : Nat
  cap : Nat
  pos : 0 < radius
  positive : 0 < cap
  bound : ∀ c s n, count (Ball c radius) s n ≤ cap

def degree (r : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => if k < r then 1 else degree r k + degree r (k-r)
termination_by k => k
decreasing_by all_goals omega

variable {r : Nat}

theorem degree_small {k : Nat} (h : k ≤ r) : degree r k = 1 := by
  cases k with
  | zero => rw [degree]
  | succ _ => rw [degree,ite_eq_left (by omega)]

theorem degree_step (r j : Nat) : degree r (j+r+1) = degree r (j+r) + degree r j := by
  rw [degree,ite_eq_right (by omega),Nat.add_sub_cancel]

theorem degree_pos (r k : Nat) : 0 < degree r k := by
  induction k with
  | zero => rw [degree];decide
  | succ k ih => rw [degree];split <;> omega

theorem degree_next (r k : Nat) : degree r k ≤ degree r (k+1) := by
  by_cases hk : k < r
  · rw [degree_small (Nat.le_of_lt hk),degree_small (by omega : k+1 ≤ r)]
    exact Nat.le_refl _
  rw [degree,ite_eq_right hk]
  omega

theorem degree_mono {j k : Nat} (h : j ≤ k) : degree r j ≤ degree r k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (degree_next _ _)

theorem degree_cap {j k : Nat} (hj : j < k) (hk : r < k) : degree r j ≤ degree r k-1 := by
  obtain ⟨i,rfl⟩ : ∃ i, k=i+r+1 := ⟨k-r-1,by omega⟩
  have := degree_mono (r:=r) (show j ≤ i+r by omega)
  have := degree_pos r i
  rw [degree_step]
  omega

def cost (r : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | m+1,j => degree r j + cost r m (j+1)

theorem cost_sum (r m j : Nat) : degree r (j+r) + cost r m j = degree r (j+m+r) := by
  induction m generalizing j with
  | zero => simp [cost]
  | succ m ih =>
    rw [cost,← Nat.add_assoc,← degree_step,show j+r+1=j+1+r by omega,ih]
    congr 1
    omega

theorem cost_all {k : Nat} (hk : r ≤ k) : cost r (k-r) 0 = degree r k-1 := by
  have h := cost_sum r (k-r) 0
  rw [show 0+(k-r)+r=k by omega,degree_small (show 0+r≤r by omega)] at h
  omega

end LangtonsAnt.Hamming.Latch
