import HammingBall

/-!
# A remote discrepancy reduces an entire time window by one radius

No modification of the actual orbit is needed. Change one bit of the
reference board at a site known to be untouched throughout the window.
-/
namespace LangtonsAnt.Hamming
open BoardTrace

private theorem near_run (s : State) (n : Nat) : Near n (run s n).pos s.pos := by
  induction n with
  | zero => simp [Near]
  | succ n ih =>
    change Near (n+1) (move (run s n).pos (turn _ _)) s.pos
    unfold Near at *
    cases turn ((run s n).board (run s n).pos) (run s n).dir <;> simp only [move] <;> omega

theorem near_window (s : State) {L i j : Nat} (hi : i < L) (hj : j < L) :
    Near L (run s i).pos (run s j).pos := by
  rcases Nat.le_total i j with h | h
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [run_add]
    have := near_run (run s i) n
    unfold Near at *
    omega
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [run_add]
    have := near_run (run s j) n
    unfold Near at *
    omega

theorem shrink {c : Board} {s : State} {k : Nat} {p : Point} (h : Ball c (k+1) s)
    (hp : s.board p ≠ c p) : Ball (flip c p) k s := by
  obtain ⟨xs,hl,hc⟩ := h
  refine ⟨xs.erase p,by rw [List.length_erase_of_mem (hc p hp)];omega,?_⟩
  intro q hq
  by_cases he : q = p
  · subst q
    rw [flip_same] at hq
    cases hs : s.board p <;> cases hb : c p <;> simp [hs,hb] at hp hq
  · rw [flip_other _ he] at hq
    exact (List.mem_erase_of_ne he).mpr (hc q hq)

theorem shrink_window {c : Board} {s : State} {k L i : Nat}
    (hi : i < L) (h : Remote c (k+1) L (run s i)) :
    ∃ p, ∀ j < L, (run s j).board p ≠ c p ∧
      (Ball c (k+1) (run s j) → Ball (flip c p) k (run s j)) := by
  obtain ⟨_,p,hp,hd⟩ := h
  have hf (j : Nat) (hj : j < L) : (run s j).board p = s.board p := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hn : (run s j).pos ≠ p := by
        intro he
        exact hd (he ▸ near_window s (show j < L by omega) hi)
      change flip (run s j).board (run s j).pos p = _
      rw [flip_other _ (Ne.symm hn),ih (by omega)]
  refine ⟨p,fun j hj => ?_⟩
  have hm : (run s j).board p ≠ c p := by rw [hf j hj,← hf i hi];exact hp
  exact ⟨hm,fun h => shrink h hm⟩

theorem remote_block (c : Board) (k L : Nat) (s : State) :
    ∃ b : Board, count (Remote c (k+1) L) s L ≤ count (Ball b k) s L := by
  by_cases h : ∃ i < L, Remote c (k+1) L (run s i)
  · obtain ⟨i,hi,hr⟩ := h
    obtain ⟨p,hp⟩ := shrink_window hi hr
    refine ⟨flip c p,?_⟩
    apply (show (slots (Remote c (k+1) L) s L).Nodup from
      List.nodup_range.filter _).length_le_of_subset
    intro j hj
    obtain ⟨hj,hb⟩ := mem_slots.mp hj
    exact mem_slots.mpr ⟨hj,(hp j hj).2 hb.1⟩
  · have he : slots (Remote c (k+1) L) s L = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      exact h ⟨j,mem_slots.mp hj⟩
    exact ⟨c,by simp [count,he]⟩

theorem zero_remote (c : Board) (L : Nat) (s : State) (n : Nat) :
    count (Remote c 0 L) s n = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro j hj
  obtain ⟨_,⟨⟨xs,hl,hc⟩,p,hp,_⟩⟩ := mem_slots.mp hj
  have he := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
  exact List.not_mem_nil (he ▸ hc p hp)

end LangtonsAnt.Hamming
