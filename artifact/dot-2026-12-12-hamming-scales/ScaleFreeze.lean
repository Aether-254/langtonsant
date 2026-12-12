import HammingThree
import HammingSparse

/-!
# Several frozen discrepancies reduce the radius simultaneously

The seed and comparison board are arbitrary. A single instant with
i distant discrepancies lowers the comparison radius by i on a whole
time window. It is the reference, not the ant state, that changes.
-/
namespace LangtonsAnt.Hamming.Scales

/-- At least i distinct remote discrepancies at a hit. -/
def Far (c : Board) (k i L : Nat) (u : State) : Prop :=
  Ball c k u ∧ ∃ xs : List Point, xs.Nodup ∧ xs.length = i ∧
    ∀ p ∈ xs, u.board p ≠ c p ∧ ¬ Near L p u.pos

theorem count_mono {P Q : State → Prop} {s : State} {n : Nat}
    (h : ∀ i < n, P (run s i) → Q (run s i)) : count P s n ≤ count Q s n := by
  apply (show (slots P s n).Nodup from List.nodup_range.filter _).length_le_of_subset
  intro i hi
  obtain ⟨hi,hp⟩ := mem_slots.mp hi
  exact mem_slots.mpr ⟨hi,h i hi hp⟩

theorem count_union_scaled {α : Type} (xs : List α) (f : α → State → Prop)
    {s : State} {n A C : Nat} (hf : ∀ x ∈ xs, A * count (f x) s n ≤ C) :
    A * count (fun u => ∃ x ∈ xs, f x u) s n ≤ xs.length*C := by
  induction xs with
  | nil => rw [count_none (by simp),Nat.mul_zero];exact Nat.zero_le _
  | cons x xs ih =>
    have hb := hf x (by simp)
    have ht := ih (fun a h => hf a (by simp [h]))
    refine Nat.le_trans (Nat.mul_le_mul_left A (count_cases (Q := f x)
      (R := fun u => ∃ a ∈ xs, f a u) ?_)) ?_
    · rintro _ _ ⟨a,ha,h⟩
      rcases List.mem_cons.mp ha with rfl | hm
      · exact Or.inl h
      · exact Or.inr ⟨a,hm,h⟩
    · rw [Nat.mul_add,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ht hb

theorem lower {xs : List Point} {k : Nat} (hd : xs.Nodup) (hl : xs.length ≤ k) (c : Board) :
    ∃ b : Board, ∀ u : State, Ball c k u → (∀ q ∈ xs, u.board q ≠ c q) →
      Ball b (k-xs.length) u := by
  induction xs generalizing c k with
  | nil => exact ⟨c,fun _ h _ => h⟩
  | cons p xs ih =>
    obtain ⟨hp,hn⟩ := List.nodup_cons.mp hd
    rw [List.length_cons] at hl
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨b,hb⟩ := ih hn (by omega : xs.length ≤ k) (flip c p)
      refine ⟨b,fun u h hm => ?_⟩
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
      apply hb u (shrink h (hm p (by simp)))
      intro q hq
      have hne : q ≠ p := fun he => hp (he ▸ hq)
      rw [flip_other _ hne]
      exact hm _ (by simp [hq])

theorem frozen {c : Board} {s : State} {L i : Nat} {p : Point} (hi : i < L)
    (hp : (run s i).board p ≠ c p) (hd : ¬ Near L p (run s i).pos) :
    ∀ j < L, (run s j).board p ≠ c p := by
  have hf (j : Nat) (hj : j < L) : (run s j).board p = s.board p := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hn : (run s j).pos ≠ p := by
        intro he
        exact hd (he ▸ near_window s (show j < L by omega) hi)
      change flip (run s j).board (run s j).pos p = _
      rw [flip_other _ (Ne.symm hn),ih (by omega)]
  intro j hj
  rw [hf j hj,← hf i hi]
  exact hp

theorem far_block (c : Board) {k i : Nat} (hi : i ≤ k) (L : Nat) (s : State) :
    ∃ b : Board, count (Far c k i L) s L ≤ count (Ball b (k-i)) s L := by
  by_cases h : ∃ t < L, Far c k i L (run s t)
  · obtain ⟨t,ht,_,xs,hd,he,hm⟩ := h
    obtain ⟨b,hb⟩ := lower hd (he ▸ hi : xs.length ≤ k) c
    refine ⟨b,count_mono (fun j hj h => ?_)⟩
    rw [← he]
    exact hb _ h.1 fun p hp => frozen ht (hm p hp).1 (hm p hp).2 j hj
  · exact ⟨c,by rw [count_none (fun i hi hp => h ⟨i,hi,hp⟩)];exact Nat.zero_le _⟩

end LangtonsAnt.Hamming.Scales
