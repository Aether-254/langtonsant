import HammingSparse

/-!
# Uniform divergence of average Hamming distance

An absolute window length depending only on the target mean suffices.
This concerns averages, not a pointwise lower bound at every late time.
-/
namespace LangtonsAnt.Hamming
open BoardTrace

/-- Every time outside the ball costs at least k+1 changes. -/
theorem outside_cost (c : Board) (k : Nat) (s : State) (n : Nat)
    (f : Nat → List Point) (hf : ∀ i < n, Covers (run s i).board c (f i)) :
    (k+1) * (n - count (Ball c k) s n) ≤
      ((List.range n).map (fun i => (f i).length)).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (fun i hi => hf i (by omega))
    rw [count_step,List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_singleton,List.sum_singleton]
    split
    · rw [Nat.add_sub_add_right];omega
    · rename_i hn
      have hl : k+1 ≤ (f n).length := Nat.lt_of_not_le (fun h => hn ⟨f n,h,hf n (by omega)⟩)
      have he := count_le (Ball c k) s n
      rw [show n+1-(count (Ball c k) s n+0)=n-count (Ball c k) s n+1 by omega,
        Nat.mul_succ]
      omega

/-- For any list covers of the differences from an arbitrary fixed
board, the time-average of their lengths exceeds any prescribed value
on all sufficiently long windows. -/
theorem average (c : Board) (s : State) (K T n : Nat) (hn : loss (2*K) 4 ≤ n)
    (f : Nat → List Point) (hf : ∀ i < n, Covers (run s (T+i)).board c (f i)) :
    K*n ≤ ((List.range n).map (fun i => (f i).length)).sum := by
  have hh := ball_sparse (2*K) 2 c s T n hn
  have hb : n ≤ 2*(n - count (Ball c (2*K)) (run s T) n) := by omega
  have ht := Nat.mul_le_mul_left K hb
  rw [← Nat.mul_assoc,Nat.mul_comm K 2] at ht
  apply Nat.le_trans ht
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ (2*K)))
  apply outside_cost
  intro i hi
  rw [← run_add]
  exact hf i hi

/-- In particular the average black count diverges uniformly in the
initial finite seed and time origin. Duplicate entries are harmless. -/
theorem black_average (s : State) (K T n : Nat) (hn : loss (2*K) 4 ≤ n)
    (f : Nat → List Point)
    (hf : ∀ i < n, ∀ p, (run s (T+i)).board p = true → p ∈ f i) :
    K*n ≤ ((List.range n).map (fun i => (f i).length)).sum := by
  apply average (fun _ => false) s K T n hn f
  intro i hi p hp
  exact hf i hi p (by simpa using hp)

theorem exact_differences (s : State) (i j : Nat) :
    ∃ xs : List Point, xs.Nodup ∧
      ∀ p, p ∈ xs ↔ (run s i).board p ≠ (run s j).board p := by
  have aux (u : State) (n : Nat) :
      ∃ xs : List Point, xs.Nodup ∧ ∀ p, p ∈ xs ↔ u.board p ≠ (run u n).board p := by
    obtain ⟨xs,hd,hc⟩ := run_cover u n
    refine ⟨xs.filter (fun p => decide (u.board p ≠ (run u n).board p)),hd.filter _,fun p => ?_⟩
    rw [List.mem_filter,decide_eq_true_eq]
    exact and_iff_right_of_imp (hc p)
  rcases Nat.le_total i j with h | h
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [run_add]
    exact aux _ _
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [run_add]
    obtain ⟨xs,hd,hx⟩ := aux (run s j) n
    exact ⟨xs,hd,fun p => (hx p).trans ne_comm⟩

/-- Actual Hamming distance, not the length of a redundant cover. -/
noncomputable def distance (s : State) (i j : Nat) : Nat :=
  (Classical.choose (exact_differences s i j)).length

/-- No finite-support assumption or existence of covers is required. -/
theorem snapshot_average (s : State) (K T n m : Nat) (hn : loss (2*K) 4 ≤ n) :
    K*n ≤ ((List.range n).map (fun i => distance s (T+i) m)).sum := by
  apply average (run s m).board s K T n hn (fun i => Classical.choose
    (exact_differences s (T+i) m))
  intro i _ p hp
  exact ((Classical.choose_spec (exact_differences s (T+i) m)).2 p).mpr hp

end LangtonsAnt.Hamming
