import LatchRank

/-!
# Rational exponential envelopes for discovery-clock degrees

No logarithm of a real algebraic number is needed. Supply an upper
root a/b of X^(r+1) − X^r − 1 and a positive integer K for absorbing
a quadratic factor. The final two integer inequalities control the
reciprocal logarithmic slope q/d and offset E.
-/
namespace LangtonsAnt.Hamming.Latch

theorem degree_root {a b r : Nat} (ha : b ≤ a)
    (hh : a^r*b+b^(r+1) ≤ a^(r+1)) (k : Nat) : b^k * degree r k ≤ a^k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hs : k ≤ r
    · rw [degree_small hs,Nat.mul_one]
      exact Nat.pow_le_pow_left ha _
    obtain ⟨j,rfl⟩ : ∃ j, k=j+r+1 := ⟨k-r-1,by omega⟩
    have h₁ : b^(j+r+1)*degree r (j+r) ≤ a^j*(a^r*b) := by
      have h := Nat.mul_le_mul_right b (ih (j+r) (by omega))
      rw [Nat.pow_add a] at h
      rw [Nat.pow_succ]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
        (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))
    have h₂ : b^(j+r+1)*degree r j ≤ a^j*b^(r+1) := by
      rw [Nat.add_assoc,Nat.pow_add b]
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right _ (ih j (by omega)))
      ac_rfl
    rw [degree_step,Nat.mul_add]
    refine Nat.le_trans (Nat.add_le_add h₁ h₂) ?_
    rw [← Nat.mul_add,Nat.add_assoc,Nat.pow_add a]
    exact Nat.mul_le_mul_left _ hh

theorem inflate (K k : Nat) : K^k * (K+k) ≤ (K+1)^k * K := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : K*(K+k.succ) ≤ (K+1)*(K+k) := by
      change K*(K+k+1) ≤ (K+1)*(K+k)
      rw [Nat.mul_succ,Nat.succ_mul]
      omega
    rw [Nat.pow_succ,Nat.pow_succ (K+1),Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ ht) ?_
    have hm := Nat.mul_le_mul_left (K+1) ih
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans hm (Nat.le_of_eq (by ac_rfl)))

theorem inflate_square (K k : Nat) :
    (K^2)^k * (K+k)^2 ≤ ((K+1)^2)^k * K^2 := by
  have h := Nat.pow_le_pow_left (inflate K k) 2
  rw [Nat.mul_pow,Nat.mul_pow ((K+1)^k),Nat.pow_right_comm K,Nat.pow_right_comm (K+1)] at h
  exact h

theorem absorb {a b A B e d q t k : Nat} (hb : 0 < b) (hB : 0 < B)
    (hx : b^k * (B*t) ≤ a^k * A)
    (hm : a^q ≤ 2^d * b^q) (hn : A^q ≤ 2^e * B^q) :
    t^q ≤ 2^(e+d*k) := by
  have hl := Nat.pow_le_pow_left hx q
  rw [Nat.mul_pow,Nat.mul_pow (a^k),Nat.mul_pow B,Nat.pow_right_comm b,
    Nat.pow_right_comm a] at hl
  have hr := Nat.mul_le_mul (Nat.pow_le_pow_left hm k) hn
  rw [Nat.mul_pow (2^d),← Nat.pow_mul 2 d k] at hr
  apply Nat.le_of_mul_le_mul_left _
    (Nat.mul_pos (Nat.pow_pos (n:=k) (Nat.pow_pos (n:=q) hb)) (Nat.pow_pos (n:=q) hB))
  rw [Nat.pow_add]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans hl (Nat.le_trans hr (Nat.le_of_eq (by ac_rfl))))

end LangtonsAnt.Hamming.Latch
