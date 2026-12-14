import CloudOrder

/-!
# Simultaneously increasing counts along one sequence of windows

Each selected site in window k+1 gets more visits than the *entire*
length of window k. No nesting of the intervals is required.
-/

namespace LangtonsAnt.RangePower.Patch
noncomputable section

structure Samples (F : Nat → Nat → Prop) (s : State) (p : Point)
    (q : Nat → Point) (T n : Nat → Nat) : Prop where
  rooted : Rooted p q
  member : ∀ k, F (T k) (n k)
  compare : ∀ k, ∀ i ≤ k,
    visits (run s (T k)) (n k) p ≤ toll i * visits (run s (T k)) (n k) (q i)
  growth : ∀ k, ∀ i ≤ k+1, (k+3) * n k < visits (run s (T (k+1))) (n (k+1)) (q i)

variable {s : State} {p : Point} {F : Nat → Nat → Prop}
  {q : Nat → Point} {T n : Nat → Nat}

theorem Samples.rapid (h : Samples F s p q T n) (k i : Nat) (hi : i ≤ k+1) :
    n k < visits (run s (T (k+1))) (n (k+1)) (q i) :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < k+3)) (h.growth _ _ hi)

theorem Samples.longer (h : Samples F s p q T n) (k : Nat) : n k < n (k+1) :=
  Nat.lt_of_lt_of_le (h.rapid k 0 (Nat.zero_le _)) (visits_le_length _ _ _)

theorem Samples.increase (h : Samples F s p q T n) (k i : Nat) (hi : i ≤ k+1) :
    visits (run s (T k)) (n k) (q i) < visits (run s (T (k+1))) (n (k+1)) (q i) :=
  Nat.lt_of_le_of_lt (visits_le_length _ _ _) (h.rapid _ _ hi)

theorem Samples.unbounded (h : Samples F s p q T n) (i : Nat) :
    Unbounded F s (q i) := by
  intro M
  have hl : ∀ k, k ≤ n k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := h.longer k;omega
  exact ⟨T (M+i+1),n (M+i+1),h.member _,
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right M i) (hl _)) (h.rapid _ _ (by omega))⟩

private theorem choose_large (h : Unbounded F s p) (K : Nat) :
    ∃ a : Nat × Nat, F a.1 a.2 ∧ K < visits (run s a.1) a.2 p := by
  obtain ⟨T,n,hf,hv⟩ := h K
  exact ⟨(T,n),hf,hv⟩

variable {G : Nat → Nat → Nat → Prop}

private def draw (h : ∀ k, Unbounded (G k) s p) (B : Nat → Nat) : Nat → Nat × Nat
  | 0 => Classical.choose (choose_large (h 0) (toll 0 * B 0))
  | k+1 => Classical.choose (choose_large (h (k+1)) (toll (k+1) * (B (k+1) + (k+3) * (draw h B k).2)))

private theorem draw_spec (h : ∀ k, Unbounded (G k) s p) (B : Nat → Nat) (k : Nat) :
    G k (draw h B k).1 (draw h B k).2 ∧
    toll k * B k < visits (run s (draw h B k).1) (draw h B k).2 p := by
  cases k with
  | zero => exact Classical.choose_spec (choose_large (h 0) (toll 0 * B 0))
  | succ k =>
    obtain ⟨hf,hv⟩ := Classical.choose_spec
      (choose_large (h (k+1)) (toll (k+1) * (B (k+1) + (k+3) * (draw h B k).2)))
    exact ⟨hf,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hv⟩

private theorem draw_rapid (h : ∀ k, Unbounded (G k) s p) (B : Nat → Nat) (k : Nat) :
    toll (k+1) * ((k+3) * (draw h B k).2) <
      visits (run s (draw h B (k+1)).1) (draw h B (k+1)).2 p := by
  have hv := (Classical.choose_spec
    (choose_large (h (k+1)) (toll (k+1) * (B (k+1) + (k+3) * (draw h B k).2)))).2
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) hv

theorem Unbounded.sample_above (h : Unbounded F s p) (B : Nat → Nat) :
    ∃ (q : Nat → Point) (T n : Nat → Nat), Samples F s p q T n ∧
      ∀ k, ∀ i ≤ k, B k < visits (run s (T k)) (n k) (q i) := by
  obtain ⟨q,hq,ho⟩ := h.order
  refine ⟨q,fun k => (draw ho B k).1,fun k => (draw ho B k).2,⟨hq,?_,?_,?_⟩,?_⟩
  · exact fun k => (draw_spec ho B k).1.1
  · exact fun k => (draw_spec ho B k).1.2
  · intro k i hi
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le (draw_rapid ho B k)
      (Nat.le_trans ((draw_spec ho B (k+1)).1.2 i hi) (Nat.mul_le_mul_right _ (toll_mono hi))))
  · intro k i hi
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le (draw_spec ho B k).2
      (Nat.le_trans ((draw_spec ho B k).1.2 i hi) (Nat.mul_le_mul_right _ (toll_mono hi))))

theorem Unbounded.sample (h : Unbounded F s p) :
    ∃ (q : Nat → Point) (T n : Nat → Nat), Samples F s p q T n := by
  obtain ⟨q,T,n,hs,_⟩ := h.sample_above id
  exact ⟨q,T,n,hs⟩

end
end LangtonsAnt.RangePower.Patch
