import BP162SharpWidth

/-!
Geometry at equality: a trajectory in a minimal strip visits each boundary
arbitrarily late, and its parity forces horizontal arrival axes there.
-/

namespace LangtonsAnt.WhiteBarrier

theorem tight_extrema (s : State) (hf : FiniteSupport s.board) (B : Int) (T : Nat)
    (hs : ∀ t, T ≤ t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+10) :
    (∀ N, ∃ t, N ≤ t ∧ weight (run s t).pos = B) ∧
    (∀ N, ∃ t, N ≤ t ∧ weight (run s t).pos = B+10) := by
  constructor
  · intro N
    obtain ⟨t,ht,he⟩ := escapes_ten_levels s hf (B+1) (N+T)
    have := hs t (by omega)
    exact ⟨t, by omega, by omega⟩
  · intro N
    obtain ⟨t,ht,he⟩ := escapes_ten_levels s hf B (N+T)
    have := hs t (by omega)
    exact ⟨t, by omega, by omega⟩

theorem tight_strip_axis (s : State) (hf : FiniteSupport s.board) (B : Int) (T : Nat)
    (hs : ∀ t, T ≤ t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+10) :
    (B+1)%2 = axisParity s := by
  by_cases ha : (B+10)%2 = axisParity s
  · obtain ⟨K,hK⟩ := vertical_top_eventually_absent (finiteSupport_run s hf T)
      (ha.trans (axisParity_run s T).symm) (fun j => by
        rw [← run_add]
        exact (hs _ (by omega)).2)
    obtain ⟨t,ht,he⟩ := (tight_extrema s hf B T hs).2 (T+K)
    have hu := hK (t-T) (by omega)
    rw [← run_add, show T+(t-T)=t by omega] at hu
    omega
  · unfold axisParity at ha ⊢
    omega

/-- All boundary hits after the start of the strip have horizontal
arrival and read white. The respective headings are W→N and E→S. -/
theorem tight_boundary (s : State) (hf : FiniteSupport s.board) (B : Int) (T : Nat)
    (hs : ∀ t, T ≤ t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+10)
    (t : Nat) (ht : T < t)
    (he : weight (run s t).pos = B ∨ weight (run s t).pos = B+10) :
    readColor s t = false ∧
    ((weight (run s t).pos = B ∧ (run s t).dir = .west ∧ (run s (t+1)).dir = .north) ∨
     (weight (run s t).pos = B+10 ∧ (run s t).dir = .east ∧ (run s (t+1)).dir = .south)) := by
  have haxis := (tight_strip_axis s hf B T hs).trans (axisParity_run s t).symm
  have hh : (run s t).dir.horizontal = true := by
    unfold axisParity at haxis
    cases hd : (run s t).dir.horizontal
    · rw [hd] at haxis
      simp at haxis
      omega
    · rfl
  cases t with
  | zero => omega
  | succ k =>
    have hprev := hs k (by omega)
    have hnext := hs (k+1+1) (by omega)
    have hp : weight (run s (k+1)).pos = weight (run s k).pos + dy (run s (k+1)).dir :=
      move_y (run s k).pos (run s (k+1)).dir
    have hn : weight (run s (k+1+1)).pos =
        weight (run s (k+1)).pos + dy (turn (readColor s (k+1)) (run s (k+1)).dir) :=
      move_y _ _
    have hd : (run s (k+1+1)).dir = turn (readColor s (k+1)) (run s (k+1)).dir := rfl
    rw [hd]
    rw [hn] at hnext
    cases hd' : (run s (k+1)).dir <;> rw [hd'] at hh hp hnext <;>
      cases hc : readColor s (k+1) <;>
      simp [-run_succ, hc, Direction.horizontal, turn, Direction.left, Direction.right, dy] at hh hp hnext ⊢ <;>
      omega

#print axioms tight_extrema
#print axioms tight_strip_axis
#print axioms tight_boundary

end LangtonsAnt.WhiteBarrier
