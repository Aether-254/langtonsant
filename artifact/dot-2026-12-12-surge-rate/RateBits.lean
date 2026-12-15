import RatePressure

/-!
# Counting bits with the small radix

The rank discount and both linear prefactors together cost at most
three bits per full group of 2^k sites, apart from a fixed level fee.
-/

namespace LangtonsAnt.RangePower.Surge.Rate
open Profile (radix)
open Mouth.Pocket.Ten (rangeSize)
noncomputable section

theorem occupation (s : State) (n : Nat) (p : Point) (k : Nat) :
    visits s n p ≤ radix (rangeSize s n) * factor ((rangeSize s n-1)/2) k := by
  by_cases hm : 0<visits s n p
  · have ht := pressure (quiet s n) (by decide) (mem_sites hm) k
    rw [Nat.mul_one] at ht
    exact ht
  · omega

theorem duration (s : State) (n k : Nat) :
    n ≤ rangeSize s n * (radix (rangeSize s n) * factor ((rangeSize s n-1)/2) k) :=
  total_visits (fun p => occupation s n p k)

private theorem binary (a : Nat) : a+1 ≤ 2^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ];omega

theorem linear (T k : Nat) : T+1 ≤ 2^(T/2^k+k) := by
  have hd := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (T/2^k)) (Nat.pow_pos (by decide))
  rw [Nat.pow_add]
  exact Nat.le_trans hd (Nat.mul_le_mul_right _ (binary _))

theorem fee (T k : Nat) : 2*((T-1)/2/2^k) ≤ T/2^k := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<2))).mpr
  rw [Nat.mul_assoc]
  have := Nat.div_mul_le_self ((T-1)/2) (2^k)
  omega

theorem bits {n T k : Nat} (h : n ≤ T * (radix T * factor ((T-1)/2) k)) :
    n.log2 ≤ (k+6)*exponent ((T-1)/2) k + 3*(T/2^k) + (2*k+5) := by
  by_cases hz : n=0
  · simp [hz]
  have hl := linear T k
  have hr : radix T ≤ 2^(5+(T/2^k+k)) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left 32 hl
  have hf : factor ((T-1)/2) k ≤
      2^((k+6)*exponent ((T-1)/2) k + T/2^k) := by
    rw [Nat.pow_add,Nat.pow_mul]
    apply Nat.mul_le_mul_left
    change (2^2)^((T-1)/2/2^k) ≤ _
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (fee T k)
  have hh := Nat.le_trans ((Nat.le_log2 hz).mp (Nat.le_refl _)) (Nat.le_trans h
    (Nat.mul_le_mul (Nat.le_of_succ_le hl) (Nat.mul_le_mul hr hf)))
  rw [←Nat.pow_add,←Nat.pow_add] at hh
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hh
  omega

end
end LangtonsAnt.RangePower.Surge.Rate
