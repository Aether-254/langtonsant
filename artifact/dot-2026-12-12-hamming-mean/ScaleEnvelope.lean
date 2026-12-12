import ScalePower

/-!
# Bounds uniform in the radius

The shape count grows with the total exponent budget, but an additive
loss of degree E absorbs it by scaling the coefficient to the E-th
power. Here the amplitude only needs a logarithm quadratic in k.
-/
namespace LangtonsAnt.Hamming.Scales

def amplitude (k : Nat) := 2^(3*k*k)

theorem amplitude_pos (k : Nat) : 0 < amplitude k := Nat.pow_pos (by decide)

theorem quota_lower (k : Nat) : k ≤ quota k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [quota_step];have := degree_pos k;omega

private theorem short_line {k : Nat} (h : 4 ≤ k) : 2*k+3 ≤ 2^k := by
  induction h with
  | refl => decide
  | step _ ih => rw [Nat.pow_succ];omega

theorem units_cap {k : Nat} (h : 4 ≤ k) : units k + k ≤ 4096^degree k := by
  let t := 2*k + quota k / 2
  have hs := short_line h
  have hu : units k ≤ 2^(2*k+4+t) := by
    unfold units
    have hp : 4 * (4 * 2^t) = 2^4 * 2^t := by rw [← Nat.mul_assoc]
    change _ * (4 * (4 * 2^t)) ≤ _
    rw [hp,Nat.add_assoc,Nat.pow_add 2 (2*k) (4+t),Nat.pow_add 2 4 t,Nat.mul_comm 2 k,Nat.pow_mul 2 k,Nat.mul_comm k 2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 2)
  have hv : k ≤ 2^(2*k+4+t) :=
    Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := k)))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hx : 2*k+4+t+1 ≤ 12*degree k := by
    have := quota_lower k
    unfold t
    rw [degree,ite_eq_right (by omega : ¬ k < 4)];omega
  change _ ≤ (2^12)^degree k
  rw [← Nat.pow_mul]
  exact Nat.le_trans (by rw [Nat.pow_succ];omega : units k + k ≤ 2^(2*k+4+t+1))
    (Nat.pow_le_pow_right (by decide) hx)

theorem amplitude_step {k : Nat} (hk : 4 ≤ k) :
    4096 * (6*k*amplitude (k-1)) ≤ amplitude k := by
  have hf : 4096*(6*k) ≤ 2^(15+k) := by
    rw [Nat.pow_add]
    have := Nat.lt_two_pow_self (n := k)
    omega
  have he : 15+k+3*(k-1)*(k-1) ≤ 3*k*k := by
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    simp only [Nat.add_sub_cancel,Nat.mul_succ,Nat.add_mul]
    omega
  rw [← Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right (amplitude (k-1)) hf) ?_
  rw [amplitude,amplitude,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) he

theorem amplitude_large {k : Nat} (hk : 4 ≤ k) : 4096 ≤ amplitude k := by
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (amplitude_pos _)))
    (amplitude_step hk)

theorem degree_growth (k : Nat) : 2^k * degree k ≤ 3^k := by
  have h (j : Nat) : 2 * (quota (j+1)+2) ≤ 3 * (quota j+2) := by
    rw [quota_step,degree];split <;> omega
  have hp (j : Nat) : 2^j * (quota j+2) ≤ 2 * 3^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
      have hh := Nat.mul_le_mul_left (2^j) (h j)
      rw [Nat.mul_left_comm (2^j) 3] at hh
      omega
  have hd : 2*degree k ≤ quota k+2 := by rw [degree];split <;> omega
  have hm := Nat.le_trans (Nat.mul_le_mul_left (2^k) hd) (hp k)
  rw [Nat.mul_left_comm] at hm
  omega

end LangtonsAnt.Hamming.Scales
