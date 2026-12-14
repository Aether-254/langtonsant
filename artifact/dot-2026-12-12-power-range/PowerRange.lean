import PowerArithmetic

/-!
# Uniform superlogarithmic distinct range

For every constant k, every sufficiently long time window visits more
than k times the binary logarithm of its duration in distinct cells.
The threshold does not depend on the initial state. In particular this
does not need finite support, eventual transience, or any speed assumption.
-/

namespace LangtonsAnt.RangePower
open Mouth.Pocket.Ten (rangeSize trace)
open Mouth.Pocket.Ten.Track (seen seen_nodup seen_mem)

theorem subexponential (r : Nat) (hr : 0 < r) :
    ∃ C : Nat, ∀ (s : State) (n : Nat), n ≤ C * 2^(rangeSize s n / r) := by
  obtain ⟨L,S,C,hL,hS,hc⟩ := scales hr
  exact ⟨C,fun s n => Nat.le_trans (duration s n hL hS) (hc _)⟩

theorem powers (r : Nat) (hr : 0 < r) :
    ∃ C : Nat, ∀ (s : State) (n : Nat), n^r ≤ C * 2^rangeSize s n := by
  obtain ⟨C,hC⟩ := subexponential r hr
  refine ⟨C^r,?_⟩
  intro s n
  have ht := Nat.pow_le_pow_left (hC s n) r
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm _ r] at ht
  exact Nat.le_trans ht (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)))

/-- The binary exponential of the number of distinct queried sites
eventually dominates every fixed polynomial in the time horizon. -/
theorem dominates (k : Nat) :
    ∃ N : Nat, ∀ n ≥ N, ∀ s : State, n^k < 2^rangeSize s n := by
  obtain ⟨C,hC⟩ := powers (k+1) (by omega)
  refine ⟨C+1,?_⟩
  intro n hn s
  have ht := hC s n
  rw [Nat.pow_succ] at ht
  have hu := Nat.mul_lt_mul_of_pos_right (show C < n by omega)
    (Nat.pow_pos (n:=rangeSize s n) (by decide : 0 < 2))
  rw [Nat.mul_comm n] at hu
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt ht hu)

theorem superlog (k : Nat) :
    ∃ N : Nat, ∀ n ≥ N, ∀ s : State, k*n.log2 < rangeSize s n := by
  obtain ⟨N,hN⟩ := dominates k
  refine ⟨N+1,?_⟩
  intro n hn s
  have ht : 2^n.log2 ≤ n := (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
  have hu := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left ht k) (hN n (by omega) s)
  rw [← Nat.pow_mul,Nat.mul_comm n.log2] at hu
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hu

theorem cover {s : State} {t n : Nat} {A : List Point}
    (ha : ∀ i, i<n → (run s (t+i)).pos ∈ A) : rangeSize (run s t) n ≤ A.length := by
  apply (seen_nodup (trace (run s t)) n).length_le_of_subset
  intro p hp
  obtain ⟨i,hi,rfl⟩ := seen_mem.mp hp
  have hv := ha i hi
  rw [run_add] at hv
  exact hv

/-- Both the window and a proposed covering set may be selected after
the entire trajectory is known. The terminal position is not charged. -/
theorem window (k : Nat) :
    ∃ N : Nat, ∀ n ≥ N, ∀ (s : State) (t : Nat) (A : List Point),
      (∀ i, i<n → (run s (t+i)).pos ∈ A) → k*n.log2 < A.length := by
  obtain ⟨N,hN⟩ := superlog k
  exact ⟨N,fun n hn s t _ ha => Nat.lt_of_lt_of_le (hN n hn (run s t)) (cover ha)⟩

end LangtonsAnt.RangePower
