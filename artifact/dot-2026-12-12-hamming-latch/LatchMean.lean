import LatchSeven
import HammingMass

/-!
# Uniform mean distance, black count and net imbalance

Every time outside a radius-k ball contributes at least k+1.
The sparse levels proved above therefore also lower-bound the mean
distance, including in windows beginning at arbitrary offsets.
The center remains fixed over a window.
-/
namespace LangtonsAnt.Hamming.Latch
open BoardTrace

theorem mean {n k : Nat} (hs : Sparse n k) (c : Board) (s : State) (T : Nat)
    (f : Nat → List Point) (hf : ∀ i < n, Covers (run s (T+i)).board c (f i)) :
    k * n ≤ ((List.range n).map (fun i => (f i).length)).sum := by
  have h := hs c s T
  have hm : k * n ≤ (k+1) * (n - count (Ball c k) (run s T) n) := by
    rw [Nat.mul_sub_left_distrib,Nat.succ_mul]
    omega
  refine Nat.le_trans hm (outside_cost _ _ _ _ _ ?_)
  intro i hi
  rw [← run_add]
  exact hf i hi

theorem level_mean (c : Board) (s : State) (T n : Nat)
    (f : Nat → List Point) (hf : ∀ i < n, Covers (run s (T+i)).board c (f i)) :
    level n * n ≤ ((List.range n).map (fun i => (f i).length)).sum :=
  mean (level_sparse n) c s T f hf

theorem outside_mean (c : Board) (s : State) (T n : Nat) (xs : List Point)
    (f : Nat → List Point) (hf : ∀ i < n, ∀ p ∉ xs, (run s (T+i)).board p ≠ c p → p ∈ f i) :
    (level n - xs.length) * n ≤ ((List.range n).map (fun i => (f i).length)).sum := by
  have h := level_mean c s T n (fun i => xs ++ f i) (by
    intro i hi p hp
    by_cases he : p ∈ xs
    · exact List.mem_append.mpr (Or.inl he)
    · exact List.mem_append.mpr (Or.inr (hf i hi p he hp)))
  have hl (j : Nat) : ((List.range j).map (fun i => (xs ++ f i).length)).sum =
      xs.length*j + ((List.range j).map (fun i => (f i).length)).sum := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ,List.map_append,List.sum_append,List.map_append,List.sum_append,ih]
      simp only [List.map_singleton,List.sum_singleton,List.length_append,Nat.mul_succ]
      omega
  rw [hl] at h
  rw [Nat.mul_sub_right_distrib]
  omega

/-- Distance from any one comparison snapshot, also valid for infinite seeds. -/
theorem snapshot_mean (s : State) (T n j : Nat) :
    level n * n ≤ ((List.range n).map (fun i => distance s (T+i) j)).sum := by
  apply level_mean (run s j).board s T n
    (fun i => Classical.choose (exact_differences s (T+i) j))
  intro i _ p hp
  exact ((Classical.choose_spec (exact_differences s (T+i) j)).2 p).mpr hp

theorem black_mean (s : State) (T n : Nat) (f : Nat → List Point)
    (hf : ∀ i < n, ∀ p, (run s (T+i)).board p = true → p ∈ f i) :
    level n * n ≤ ((List.range n).map (fun i => (f i).length)).sum := by
  apply level_mean (fun _ => false) s T n f
  intro i hi p hp
  exact hf i hi p (by simpa using hp)

/-- For a duplicate-free input, these are exact black-cell counts by
`FiniteState.nodup_run`; for redundant lists they are cover lengths. -/
theorem finite_mean (s : FiniteState) (T n : Nat) :
    level n * n ≤ ((List.range n).map (fun i => (s.run (T+i)).black.length)).sum := by
  apply black_mean s.toState T n (fun i => (s.run (T+i)).black)
  intro i _ p hp
  rw [← s.toState_run] at hp
  exact of_decide_eq_true hp

/-- The accumulated net right-minus-left prefix imbalance has a
lower bound with the initial black count subtracted, not a claim
that individual prefixes have positive imbalance. -/
theorem imbalance_mean (s : FiniteState) (hd : s.black.Nodup) (T n : Nat) :
    ((level n : Int) - s.black.length) * n ≤
      ((List.range n).map (fun i => wordGrowthInt (T+i) (readColor s.toState))).sum := by
  have h (m : Nat) :
      ((List.range m).map (fun i => wordGrowthInt (T+i) (readColor s.toState))).sum =
        (((List.range m).map (fun i => (s.run (T+i)).black.length)).sum : Nat) -
          (s.black.length : Int) * m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ,List.map_append,List.sum_append,List.map_append,List.sum_append,ih]
      simp only [List.map_singleton,List.sum_singleton,Int.natCast_add,Int.natCast_succ,
        Int.mul_add,Int.mul_one,← s.black_length_run hd]
      omega
  rw [h,Int.sub_mul]
  have ht := Int.ofNat_le.mpr (finite_mean s T n)
  rw [Int.natCast_mul] at ht
  omega

end LangtonsAnt.Hamming.Latch
