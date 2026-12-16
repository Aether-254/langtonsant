import QuietPolyProduct

/-!
# A two-sided polynomial estimate for the uniform alphabet

Only the upper estimate is an ant coding result. The lower
estimate measures the uniform optimum in the relaxed problem.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePoly
open HuePascal (cap)

theorem root {x y : Nat} (h : x^2≤y^2) : x≤y := by
  by_cases hl : y<x
  · have := Nat.pow_lt_pow_left hl (by decide : 2≠0)
    omega
  omega

theorem square (n : Nat) : (2^n)^2=4^n := by
  rw [←Nat.pow_mul,Nat.mul_comm n 2,Nat.pow_mul]

theorem fourth (x : Nat) : (x^2)^2=x^4 := by rw [←Nat.pow_mul]

theorem smooth (n : Nat) : (7*n+16)^2*cap n≤324*2^n := by
  apply root
  rw [Nat.mul_pow,Nat.mul_pow,fourth,square]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (weight_product n)) (top n)

theorem upper (n : Nat) : (n+2)^2*cap n≤7*2^n := by
  apply Nat.le_of_mul_le_mul_left (c:=49) _ (by decide)
  calc
    _ = (7*(n+2))^2*cap n := by rw [Nat.mul_pow,←Nat.mul_assoc]
    _ ≤ (7*n+16)^2*cap n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ 324*2^n := smooth n
    _ ≤ 49*(7*2^n) := by omega

theorem lower (n : Nat) : 4*2^n≤(n+4)^2*cap n := by
  apply root
  rw [Nat.mul_pow,Nat.mul_pow,square,fourth]
  calc
    _ ≤ 16*(HuePascal.stagger allowance n*cap n^2) := Nat.mul_le_mul_left 16 (bottom n)
    _ = 16*HuePascal.stagger allowance n*cap n^2 := by rw [Nat.mul_assoc]
    _ ≤ (n+4)^4*cap n^2 := Nat.mul_le_mul_right _ (allowance_product n)

theorem sandwich (n : Nat) :
    4*2^n≤(n+4)^2*cap n ∧ (n+2)^2*cap n≤7*2^n :=
  ⟨lower n,upper n⟩

end LangtonsAnt.BlackCountBound.Sluice.HuePoly
