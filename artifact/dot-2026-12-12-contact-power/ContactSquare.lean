import ContactEnvelope

/-!
# An explicit dyadic inverse, with coefficient two on log log n

For all k, (cutoff k)^2 ≤ 2^(k+12). All logarithms here are
integer base-two logarithms.
-/
namespace LangtonsAnt.Hamming.Contact

-- This short range covers the maximum of the polynomial/exponential ratio.
private theorem initial :
    ∀ k ∈ List.range 65, 9 * (budget k)^2 * 841^k ≤ 25 * 2^12 * 882^k := by
  decide +kernel

private theorem grow {k : Nat} (h : 64 ≤ k) :
    841*(budget (k+1))^2 ≤ 882*(budget k)^2 := by
  have ht : 42*budget (k+1) ≤ 43*budget k := by
    have := Nat.mul_le_mul_right k h
    unfold budget
    simp only [Nat.mul_succ,Nat.add_mul,Nat.one_mul]
    omega
  have hh := Nat.pow_le_pow_left ht 2
  rw [Nat.mul_pow,Nat.mul_pow 43] at hh
  omega

private theorem square (k : Nat) :
    9 * (budget k)^2 * 841^k ≤ 25 * 2^12 * 882^k := by
  by_cases hk : k < 64
  · exact initial _ (List.mem_range.mpr (by omega))
  have h : 64 ≤ k := by omega
  clear hk
  induction h with
  | refl => exact initial _ (List.mem_range.mpr (by decide))
  | @step k hk ih =>
    have hm := Nat.mul_le_mul_left (9*841^k) (grow hk)
    have ht := Nat.mul_le_mul_left 882 ih
    rw [Nat.pow_succ 841,Nat.pow_succ 882]
    exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hm)
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ht (Nat.le_of_eq (by ac_rfl))))

theorem cutoff_square (k : Nat) : (cutoff k)^2 ≤ 2^(k+12) := by
  by_cases hk : k < 2
  · have he : k = 0 ∨ k = 1 := by omega
    rcases he with rfl|rfl <;> decide
  have hd := Nat.pow_le_pow_left (degree_growth (k := k) (by omega)) 2
  rw [Nat.mul_pow,Nat.mul_pow 5,Nat.mul_pow 3,Nat.pow_right_comm 21,
    Nat.pow_right_comm 29] at hd
  change 25 * 441^k * (degree k)^2 ≤ 9 * 841^k at hd
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < 25 by decide)
    (Nat.pow_pos (a := 441) (n := k) (by decide)))
  rw [cutoff,Nat.mul_pow,Nat.mul_left_comm]
  refine Nat.le_trans (Nat.mul_le_mul_left _ hd) ?_
  have hh := square k
  rw [show 882 = 2*441 by decide,Nat.mul_pow] at hh
  rw [Nat.pow_add 2 k 12]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hh (Nat.le_of_eq (by ac_rfl)))

theorem cutoff_le {k L : Nat} (h : k+12 ≤ 2*L) : cutoff k ≤ 2^L := by
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  rw [← Nat.pow_mul,Nat.mul_comm L 2]
  exact Nat.le_trans (cutoff_square k) (Nat.pow_le_pow_right (by decide) h)

/-- Double the base-two double logarithm, less twelve, truncated at zero. -/
def level (n : Nat) := 2*(n.log2).log2-12

theorem level_cutoff (n : Nat) (h : 0 < level n) : 2^cutoff (level n) ≤ n := by
  have hh : level n+12 ≤ 2*(n.log2).log2 := by unfold level at *;omega
  have hn : n.log2 ≠ 0 := by
    intro he
    simp [he] at hh
  have hp : n ≠ 0 := by intro he;subst n;exact hn rfl
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_trans (cutoff_le hh)
    (Nat.log2_self_le hn))) (Nat.log2_self_le hp)

theorem level_sparse (c : Board) (s : State) (T n : Nat) :
    (level n+1) * count (Ball c (level n)) (run s T) n ≤ n := by
  by_cases h : 0 < level n
  · exact cutoff_sparse _ c s T n (level_cutoff n h)
  · rw [show level n = 0 by omega,Nat.one_mul]
    exact count_le _ _ _

end LangtonsAnt.Hamming.Contact
