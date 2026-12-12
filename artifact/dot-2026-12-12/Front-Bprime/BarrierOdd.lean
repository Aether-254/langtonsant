import BarrierEscape

/-!
An odd span has one edge with vertical arrival axis. Such an edge cannot
be hit infinitely often on a finite-support board: all its post-initial
visits would have to read black. This extends a barrier by one layer.
-/

namespace LangtonsAnt.WhiteBarrier

theorem vertical_top_black {s : State} {H : Int}
    (haxis : H % 2 = axisParity s) (hupper : ∀ j, weight (run s j).pos ≤ H)
    {t : Nat} (ht : 1 ≤ t) (he : weight (run s t).pos = H) :
    (run s t).board (run s t).pos = true := by
  have haxis' := axisParity_run s t
  unfold axisParity at haxis'
  rw [he] at haxis'
  have hv : (run s t).dir.horizontal = false := by
    cases hx : (run s t).dir.horizontal
    · rfl
    · rw [hx] at haxis'
      change (H+1)%2 = axisParity s at haxis'
      omega
  cases t with
  | zero => omega
  | succ k =>
    have hmove : move (run s k).pos (run s (k+1)).dir = (run s (k+1)).pos := rfl
    have hin : weight (run s k).pos ≤ weight (run s (k+1)).pos := by
      rw [he]; exact hupper k
    have hout : weight (move (run s (k+1)).pos
          (turn ((run s (k+1)).board (run s (k+1)).pos) (run s (k+1)).dir)) ≤
        weight (run s (k+1)).pos := by
      rw [he]; exact hupper (k+1+1)
    rw [corner_color hmove hin hout, hv]
    rfl

theorem vertical_top_eventually_absent {s : State} {H : Int}
    (hf : FiniteSupport s.board) (haxis : H % 2 = axisParity s)
    (hupper : ∀ j, weight (run s j).pos ≤ H) :
    ∃ T, ∀ j, T ≤ j → weight (run s j).pos < H := by
  obtain ⟨cells,hcells⟩ := finiteSupport_run s hf 1
  have hmem : ∀ t, 1 ≤ t → ∀ p, weight p = H → (run s t).board p = true → p ∈ cells := by
    intro t ht
    induction t with
    | zero => omega
    | succ k ih =>
      intro p he hb
      by_cases hz : k = 0
      · subst k; exact hcells p hb
      change flip (run s k).board (run s k).pos p = true at hb
      by_cases hp : p = (run s k).pos
      · subst p
        rw [flip_same, vertical_top_black haxis hupper (by omega) he] at hb
        contradiction
      · rw [flip_other _ hp] at hb
        exact ih (by omega) p he hb
  obtain ⟨T,hT⟩ := recurrent_tail (fun j => (run s j).pos) cells
  refine ⟨T+1, ?_⟩
  intro j hj
  by_cases he : weight (run s j).pos = H
  · have hrec := hT j (by omega)
      (hmem j (by omega) _ he (vertical_top_black haxis hupper (by omega) he))
    exfalso
    apply recurrent_not_fixed_color s _ hrec 1 true
    intro t ht heq
    rw [← heq]
    exact vertical_top_black haxis hupper ht (heq ▸ he)
  · have := hupper j
    omega

theorem vertical_top_strip_impossible {n : Nat} (hblock : BlocksEast n)
    {s : State} (hf : FiniteSupport s.board) {H : Int} (ha : H % 2 = axisParity s)
    (hs : ∀ t, H - n - 1 ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ H) : False := by
  obtain ⟨T,hT⟩ := vertical_top_eventually_absent hf ha (fun j => (hs j).2)
  obtain ⟨t,ht,he⟩ := escapes_strip_after hblock s hf (H-n-1) T
  have := hT t ht
  have := (hs t).1
  omega

theorem escapes_odd_strip {n : Nat} (hblock : BlocksEast n) (hn : n % 2 = 0)
    (s : State) (hf : FiniteSupport s.board) (B : Int) :
    ∃ t, weight (run s t).pos < B ∨ B + n + 1 < weight (run s t).pos := by
  apply Classical.byContradiction; intro h
  have hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B + n + 1 := by
    intro t
    have hh : ¬ (weight (run s t).pos < B ∨ B + n + 1 < weight (run s t).pos) :=
      fun he => h ⟨t,he⟩
    omega
  by_cases ha : (B + n + 1) % 2 = axisParity s
  · apply vertical_top_strip_impossible hblock hf ha
    intro t; have := hs t; omega
  · have hb : (-B) % 2 = axisParity (rotateState .south s) := by
      have hh : (n:Int) % 2 = 0 := by omega
      unfold axisParity at ha ⊢
      cases hd : s.dir <;> simp [hd,rotateState,rotatePoint,rotateDir,Direction.horizontal,
        Direction.right,weight] at ha ⊢ <;> omega
    apply vertical_top_strip_impossible hblock (finiteSupport_rotate hf .south) hb
    intro t
    rw [rotate_run]
    have := hs t
    simp only [rotateState,rotatePoint,weight] at this ⊢
    omega

end LangtonsAnt.WhiteBarrier
