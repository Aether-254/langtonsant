import A211QuotientPotential

namespace A217

-- Integer-scaled affine time coordinates on an actually unbounded ray.
theorem affine_slope_le (a b c d : Int)
    (ordered : forall n : Nat, a * (n : Int) + b <= c * (n : Int) + d) :
    a <= c := by
  by_cases hn : a <= c
  · exact hn
  apply False.elim
  have hdiff : 1 <= a - c := by omega
  let n : Nat := (d - b + 1).toNat
  have hzero := ordered 0
  have hncast : (n : Int) = d - b + 1 := by
    dsimp [n]
    omega
  have hnonneg : 0 <= (n : Int) := by omega
  have hm := Int.mul_le_mul_of_nonneg_right hdiff hnonneg
  have ho := ordered n
  rw [Int.sub_mul] at hm
  simp only [Int.one_mul] at hm
  omega

-- Tightness removes the primary term only; the unbounded order is essential.
theorem tight_lex_slope (phiU phiV a b c d : Int)
    (tight : phiU = phiV)
    (ordered : forall n : Nat,
      Or (phiU < phiV) (And (phiU = phiV) (a * (n : Int) + b <= c * (n : Int) + d))) :
    a <= c := by
  apply affine_slope_le a b c d
  intro n
  rcases ordered n with h | h
  · omega
  · exact h.2

-- A finite window admits unequal slopes even with a tight primary coordinate.
theorem finite_window_control (N n : Nat) (hn : n <= N) :
    (1 : Int) * (n : Int) <= 0 * (n : Int) + (N : Int) := by omega

end A217
#print axioms A217.affine_slope_le
#print axioms A217.tight_lex_slope
#print axioms A217.finite_window_control
