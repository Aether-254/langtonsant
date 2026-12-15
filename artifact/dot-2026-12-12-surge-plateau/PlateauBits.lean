import PlateauPressure

/-!
# Counting bits with the small radix

The rank discount and both linear prefactors together cost at most
three bits per full group of 2^k sites, apart from a fixed level fee.
-/

namespace LangtonsAnt.RangePower.Surge.Plateau
open Profile (radix)
open Rate (linear)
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

theorem binary_cost {n T k e : Nat}
    (h : n ≤ T * (radix T * (Rate.base k^e * 4^((T-1)/2/2^k)))) :
    n.log2 ≤ (k+6)*e + 3*(T/2^k) + (2*k+5) := by
  by_cases hz : n=0
  · simp [hz]
  have hl := linear T k
  have hr : radix T ≤ 2^(5+(T/2^k+k)) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left 32 hl
  have hf : Rate.base k^e * 4^((T-1)/2/2^k) ≤
      2^((k+6)*e + T/2^k) := by
    rw [Nat.pow_add,Nat.pow_mul]
    apply Nat.mul_le_mul_left
    change (2^2)^((T-1)/2/2^k) ≤ _
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Rate.fee T k)
  have hh := Nat.le_trans ((Nat.le_log2 hz).mp (Nat.le_refl _)) (Nat.le_trans h
    (Nat.mul_le_mul (Nat.le_of_succ_le hl) (Nat.mul_le_mul hr hf)))
  rw [←Nat.pow_add,←Nat.pow_add] at hh
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hh
  omega

theorem bits (s : State) (n k : Nat) :
    n.log2 ≤ (k+6)*exponent ((rangeSize s n-1)/2) k +
      3*(rangeSize s n/2^k) + (2*k+5) :=
  binary_cost (duration s n k)

end
end LangtonsAnt.RangePower.Surge.Plateau
