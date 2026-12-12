import HammingThree

/-!
# Four discrepancies eventually survive outside any prescribed finite set

A set of m ignored cells multiplies the visit bound by at most 2^m,
because each of their reference bits can be toggled independently.
This is a pointwise statement at all sufficiently late times, not a
density statement.
-/
namespace LangtonsAnt.Hamming
open LowBlack BoardTrace

def ExceptOn (c : Board) (xs : List Point) (s : State) : Prop :=
  ∃ ys : List Point, ys.length ≤ 3 ∧
    ∀ p, s.board p ≠ c p → p ∈ xs ∨ p ∈ ys

theorem except_step {c : Board} {xs : List Point} {q : Point} {s : State}
    (h : ExceptOn c (q::xs) s) : ExceptOn c xs s ∨ ExceptOn (flip c q) xs s := by
  obtain ⟨ys,hl,hc⟩ := h
  by_cases he : s.board q = c q
  · left
    refine ⟨ys,hl,fun p hp => ?_⟩
    rcases hc p hp with hm | hm
    · exact Or.inl ((List.mem_cons.mp hm).resolve_left (fun hq => hp (hq ▸ he)))
    · exact Or.inr hm
  · right
    refine ⟨ys,hl,fun p hp => ?_⟩
    by_cases hq : p = q
    · subst p
      rw [flip_same] at hp
      cases hs : s.board q <;> cases ht : c q <;> simp [hs,ht] at he hp
    · rw [flip_other _ hq] at hp
      exact (hc p hp).imp (fun hm => (List.mem_cons.mp hm).resolve_left hq) id

theorem except_bound (c : Board) (xs : List Point) (s : State) (n : Nat) :
    count (ExceptOn c xs) s n ≤ 149184 * 2^xs.length := by
  induction xs generalizing c with
  | nil =>
    have he : ExceptOn c [] = Ball c 3 := by
      funext u
      simp [ExceptOn,Ball,Covers]
    rw [he,List.length_nil,Nat.pow_zero,Nat.mul_one]
    exact three_bound c s n
  | cons p xs ih =>
    have h := count_cases (s := s) (n := n) (P := ExceptOn c (p::xs))
      (Q := ExceptOn c xs) (R := ExceptOn (flip c p) xs) (fun _ _ hp => except_step hp)
    have := ih c
    have := ih (flip c p)
    rw [List.length_cons,Nat.pow_succ,← Nat.mul_assoc]
    omega

theorem escaping_difference (s : State) (c : Board) (xs : List Point) :
    ∃ T, ∀ n ≥ T, ∀ ys : List Point,
      (∀ p, p ∉ xs → (run s n).board p ≠ c p → p ∈ ys) → 4 ≤ ys.length := by
  obtain ⟨T,hT⟩ := eventual_avoid (except_bound c xs s)
  refine ⟨T,fun n hn ys hy => Nat.lt_of_not_le fun hl => hT n hn ⟨ys,hl,?_⟩⟩
  intro p hp
  by_cases h : p ∈ xs
  · exact Or.inl h
  · exact Or.inr (hy p h hp)

theorem escaping_black (s : State) (xs : List Point) :
    ∃ T, ∀ n ≥ T, ∀ ys : List Point,
      (∀ p, p ∉ xs → (run s n).board p = true → p ∈ ys) → 4 ≤ ys.length := by
  simpa using escaping_difference s (fun _ => false) xs

private theorem partition_length (xs ys : List Point) :
    (ys.filter (fun p => decide (p ∈ xs))).length +
    (ys.filter (fun p => decide (p ∉ xs))).length = ys.length := by
  induction ys with
  | nil => simp
  | cons p ys ih =>
    by_cases hp : p ∈ xs <;> simp [hp] at ih ⊢ <;> omega

/-- Persistent marks do not count toward the four escaping marks. -/
theorem cluster_four {s : State} {k : Nat} (a : Cluster s k) : a.marks.length + 4 ≤ k := by
  obtain ⟨T,hT⟩ := escaping_black s a.marks
  obtain ⟨n,hn,hs⟩ := a.often T
  obtain ⟨ys,hl,hc⟩ := a.small n hs
  have hm : a.marks ⊆ ys.filter (fun p => decide (p ∈ a.marks)) :=
    fun p hp => List.mem_filter.mpr ⟨hc p (a.marked n hs p hp),decide_eq_true hp⟩
  have hg := a.unique.length_le_of_subset hm
  have he := hT n hn (ys.filter fun p => decide (p ∉ a.marks))
    (fun p hp hb => List.mem_filter.mpr ⟨hc p hb,decide_eq_true hp⟩)
  have := partition_length a.marks ys
  omega

end LangtonsAnt.Hamming
