import ScaleUniform

/-!
# Inverting the cutoff: a dyadic threshold linear in log log n

For all k, (cutoff k)^3 ≤ 2^(27+2*k). All logarithms here are
integer base-two logarithms. No real analysis is used.
-/
namespace LangtonsAnt.Hamming.Scales

private def F (k : Nat) := 3*k*k+k+1

-- This small range covers the maximum of the cubic/exponential ratio.
private theorem initial : ∀ k ∈ List.range 38, (F k)^3 * 27^k ≤ 2^(27+5*k) := by
  decide +kernel

private theorem grow {k : Nat} (h : 37 ≤ k) : 27*(F (k+1))^3 ≤ 32*(F k)^3 := by
  have ht : 18 * F (k+1) ≤ 19 * F k := by
    have := Nat.mul_le_mul_right k h
    unfold F
    simp only [Nat.mul_succ,Nat.add_mul,Nat.mul_assoc]
    omega
  have hh := Nat.pow_le_pow_left ht 3
  rw [Nat.mul_pow,Nat.mul_pow 19] at hh
  omega

private theorem cubic (k : Nat) : (F k)^3 * 27^k ≤ 2^(27+5*k) := by
  by_cases hk : k < 37
  · exact initial _ (List.mem_range.mpr (by omega))
  have h : 37 ≤ k := by omega
  clear hk
  induction h with
  | refl => exact initial _ (List.mem_range.mpr (by decide))
  | @step k hk ih =>
    have ht := Nat.mul_le_mul_right (27^k) (grow hk)
    rw [Nat.mul_assoc,Nat.mul_assoc 32] at ht
    change 27*((F k.succ)^3*27^k) ≤ 32*((F k)^3*27^k) at ht
    rw [Nat.pow_succ 27,Nat.mul_succ 5,← Nat.add_assoc,Nat.pow_add _ _ 5]
    rw [Nat.mul_comm (27^k) 27,← Nat.mul_assoc,Nat.mul_comm _ 27,Nat.mul_assoc]
    omega

theorem cutoff_cube (k : Nat) : (cutoff k)^3 ≤ 2^(27+2*k) := by
  have hg := Nat.pow_le_pow_left (degree_growth k) 3
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm k 3,Nat.pow_mul 3 3] at hg
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 2) (n := 3*k) (by decide))
  change 2^(3*k) * (F k * degree k)^3 ≤ _
  rw [Nat.mul_pow,Nat.mul_left_comm,← Nat.pow_add]
  rw [show 3*k+(27+2*k) = 27+5*k by omega]
  exact Nat.le_trans (Nat.mul_le_mul_left ((F k)^3) hg) (cubic k)

theorem cutoff_le {k L : Nat} (h : 27+2*k ≤ 3*L) : cutoff k ≤ 2^L := by
  apply (Nat.pow_le_pow_iff_left (n := 3) (by decide)).mp
  rw [← Nat.pow_mul,Nat.mul_comm L 3]
  exact Nat.le_trans (cutoff_cube k) (Nat.pow_le_pow_right (by decide) h)

/-- floor(3/2 times the positive part of the double logarithm minus nine). -/
def level (n : Nat) := 3*((n.log2).log2-9) / 2

theorem level_cutoff (n : Nat) (h : 0 < level n) : 2^cutoff (level n) ≤ n := by
  have hh : 27+2*level n ≤ 3*(n.log2).log2 := by unfold level at *;omega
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

end LangtonsAnt.Hamming.Scales
