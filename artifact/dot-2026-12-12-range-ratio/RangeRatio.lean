import RatioBudget

/-!
# An explicit superlogarithmic range bound at every horizon

All three logarithms are floored binary logarithms, with log₂ 0 = 0.
-/

namespace LangtonsAnt.RangePower
open Mouth.Pocket.Ten (rangeSize)

private theorem small_scale {m q t S : Nat} (hm : 0<m) (hq : q=m.log2)
    (ht : t=q.log2) (hs : S+(2*t+7)=q) : 32*S*S*2^S ≤ m := by
  have hu : S ≤ 2^(t+1) := Nat.le_trans (show S≤q by omega)
    (Nat.le_of_lt ((Nat.log2_lt (by omega : q≠0)).mp (by omega)))
  calc
    _ ≤ 2^5 * 2^(t+1) * 2^(t+1) * 2^S :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hu)
    _ = 2^q := by rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add];congr 1;omega
    _ ≤ m := (Nat.le_log2 (by omega)).mp (by omega)

private theorem slack (s : State) (n m q t : Nat) (hm : m=n.log2)
    (hq : q=m.log2) (ht : t=q.log2) :
    m*q ≤ (125+24*t)*rangeSize s n + (2*t+8)*m := by
  let S := q-(2*t+7)
  let b := 5+t
  let T := rangeSize s n
  have hb : (5+24*b)*T = (125+24*t)*T := by unfold b;congr 1;omega
  have hc : m ≤ 4*T := by rw [hm];exact coarse s n
  have hs : S*m ≤ m + (125+24*t)*T := by
    by_cases hi : b ≤ 3*S
    · have he : S+(2*t+7)=q := by unfold b at hi;unfold S at hi ⊢;omega
      have hm' : 0 < m := by have := Nat.log2_le_self m;omega
      have hs' : S ≤ 2^(t+1) := Nat.le_trans (show S≤q by omega)
        (Nat.le_of_lt ((Nat.log2_lt (by omega : q≠0)).mp (by omega)))
      have hscale : 16*S ≤ 2^b := by
        have ha := Nat.mul_le_mul_left 16 hs'
        rw [show b = 4+(t+1) by unfold b;omega,Nat.pow_add]
        exact ha
      have hu : S*m ≤ 32*S*S*2^S + (5+24*b)*T := by
        rw [hm]
        exact log_budget s n (by unfold b at hi;omega) hi hscale
      rw [hb] at hu
      exact Nat.le_trans hu (Nat.add_le_add_right (small_scale hm' hq ht he) _)
    · have hi' : 4*S ≤ 125+24*t := by unfold b at hi;omega
      apply Nat.le_trans (Nat.mul_le_mul_left S hc)
      rw [Nat.mul_left_comm,← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right T hi') (Nat.le_add_left _ _)
  have he : q ≤ S+(2*t+7) := by unfold S;omega
  have hu := Nat.mul_le_mul_right m he
  rw [Nat.mul_comm m]
  change _ ≤ (125+24*t)*T + (2*t+8)*m
  rw [Nat.add_mul] at hu
  rw [show 2*t+8=2*t+7+1 by omega,Nat.succ_mul (2*t+7) m]
  omega

private theorem envelope (t : Nat) (ht : 7≤t) :
    (2*t+8)*(157+32*t) ≤ 80*2^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases he : t=6
    · rw [he];decide
    have hi := ih (by omega)
    have hu := Nat.mul_le_mul
      (show 3*(2*(t+1)+8) ≤ 4*(2*t+8) by omega)
      (show 2*(157+32*(t+1)) ≤ 3*(157+32*t) by omega)
    rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 4] at hu
    rw [Nat.pow_succ,← Nat.mul_assoc]
    omega

private theorem absorb {m q t T : Nat} (ht : t=q.log2)
    (hc : m ≤ 4*T) (hs : m*q ≤ (125+24*t)*T + (2*t+8)*m) :
    (2*t+8)*m ≤ 80*T := by
  by_cases hi : t≤6
  · apply Nat.le_trans (Nat.mul_le_mul_left _ hc)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right T (by omega)
  have ht' : 7≤t := by omega
  have hq : 0<q := by have := Nat.log2_le_self q;omega
  have hl : 2^t ≤ q := (Nat.le_log2 (by omega)).mp (by omega)
  have hu := Nat.mul_le_mul_left (2*t+8) hc
  have ha : m*q ≤ (157+32*t)*T := by
    apply Nat.le_trans hs
    apply Nat.le_trans (Nat.add_le_add_left hu _)
    rw [← Nat.mul_assoc,← Nat.add_mul]
    apply Nat.mul_le_mul_right
    omega
  apply Nat.le_of_mul_le_mul_right _ hq
  rw [Nat.mul_assoc]
  calc
    _ ≤ (2*t+8)*((157+32*t)*T) := Nat.mul_le_mul_left _ ha
    _ ≤ 80*2^t*T := by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ (envelope t ht')
    _ ≤ 80*q*T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
    _ = 80*T*q := by ac_rfl

/-- Let m = floor(log₂ n), q = floor(log₂ m), t = floor(log₂ q).
The range is the number of distinct queries at times 0,…,n−1. -/
theorem ratio (s : State) (n : Nat) :
    n.log2 * n.log2.log2 ≤ (205+24*n.log2.log2.log2)*rangeSize s n := by
  have hs := slack s n _ _ _ rfl rfl rfl
  have hu := absorb rfl (coarse s n) hs
  apply Nat.le_trans hs
  apply Nat.le_trans (Nat.add_le_add_left hu _)
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  omega

theorem window_ratio (s : State) (t n : Nat) (A : List Point)
    (ha : ∀ i, i<n → (run s (t+i)).pos ∈ A) :
    n.log2 * n.log2.log2 ≤ (205+24*n.log2.log2.log2)*A.length :=
  Nat.le_trans (ratio (run s t) n) (Nat.mul_le_mul_left _ (cover ha))

end LangtonsAnt.RangePower
