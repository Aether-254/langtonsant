import CrossTen

/-!
# Uniformly many distinct cells outside every ten-by-ten axial cross
-/

namespace LangtonsAnt.Mouth.Pocket.Ten

variable {s : State} {X Y : Int} {n K : Nat}

private theorem far (s : State) (r : Nat) :
    ∃ i, (run s i).pos.1+r<s.pos.1 ∨ s.pos.1+r<(run s i).pos.1 ∨
      (run s i).pos.2+r<s.pos.2 ∨ s.pos.2+r<(run s i).pos.2 := by
  let cells := (List.range (2*r+1)).flatMap fun i : Nat =>
    (List.range (2*r+1)).map fun j : Nat =>
      (s.pos.1-r+(i:Int),s.pos.2-r+(j:Int))
  obtain ⟨i,hi⟩ := escapes_finite_set s cells
  refine ⟨i,?_⟩
  apply Classical.byContradiction
  intro hn
  apply hi
  apply List.mem_flatMap.mpr
  refine ⟨((run s i).pos.1-s.pos.1+r).toNat,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨((run s i).pos.2-s.pos.2+r).toNat,
    List.mem_range.mpr (by omega),by apply Prod.ext <;> dsimp only <;> omega⟩

/-- No Cartesian product of two lists of K levels can cover all the leaks.
The cross and both lists may be selected after seeing the prefix. -/
theorem cross_levels (hf : FiniteSupport s.board) (K : Nat) :
    ∃ N, ∀ n≥N, ∀ X Y : Int, ∀ U V : List Int, U.length≤K → V.length≤K →
      ∃ t, t<n ∧ exteriorCross X Y (run s t).pos ∧
        ((run s t).pos.1∉U ∨ (run s t).pos.2∉V) := by
  obtain ⟨ink,hs⟩ := hf
  obtain ⟨i,hi⟩ := far s (20*(ink.length+K)+241)
  refine ⟨i,?_⟩
  intro n hn X Y U V hu hv
  apply Classical.byContradiction
  intro hc
  have hU : ∀ t, t<n → exteriorCross X Y (run s t).pos → (run s t).pos.1∈U := by
    intro t ht h
    apply Classical.byContradiction
    intro bad
    exact hc ⟨t,ht,h,Or.inl bad⟩
  have hV : ∀ t, t<n → exteriorCross X Y (run s t).pos → (run s t).pos.2∈V := by
    intro t ht h
    apply Classical.byContradiction
    intro bad
    exact hc ⟨t,ht,h,Or.inr bad⟩
  have h₁ := cross_width hs hU hn (Nat.zero_le _)
  have h₂ := cross_width hs hU (Nat.zero_le _) hn
  have h₃ := cross_height hs hV hn (Nat.zero_le _)
  have h₄ := cross_height hs hV (Nat.zero_le _) hn
  rw [run_zero] at h₁ h₂ h₃ h₄
  omega

theorem cross_cover (hf : FiniteSupport s.board) (K : Nat) :
    ∃ N, ∀ n≥N, ∀ X Y : Int, ∀ cells : List Point, cells.length≤K →
      ∃ t, t<n ∧ exteriorCross X Y (run s t).pos ∧ (run s t).pos∉cells := by
  obtain ⟨N,hN⟩ := cross_levels hf K
  refine ⟨N,?_⟩
  intro n hn X Y cells hc
  obtain ⟨t,ht,hx,he⟩ := hN n hn X Y (cells.map Prod.fst) (cells.map Prod.snd)
    (by simpa using hc) (by simpa using hc)
  refine ⟨t,ht,hx,?_⟩
  intro hm
  rcases he with h|h
  · exact h (List.mem_map.mpr ⟨_,hm,rfl⟩)
  · exact h (List.mem_map.mpr ⟨_,hm,rfl⟩)

theorem cross_divergence (hf : FiniteSupport s.board) (K : Nat) :
    ∃ N, ∀ n≥N, ∀ X Y : Int, K < (leakCells X Y s n).length := by
  obtain ⟨N,hN⟩ := cross_cover hf K
  refine ⟨N,?_⟩
  intro n hn X Y
  apply Nat.lt_of_not_ge
  intro hk
  obtain ⟨t,ht,hx,he⟩ := hN n hn X Y _ hk
  exact he (leak_mem ht hx)

/-- The escape is arbitrarily late, with a common finite horizon even
when the two placements are selected separately for each horizon. -/
theorem cross_escape (hf : FiniteSupport s.board) (T : Nat) :
    ∃ N, ∀ X Y : Int, ∃ t, T≤t ∧ t<N ∧ exteriorCross X Y (run s t).pos := by
  obtain ⟨N,hN⟩ := cross_cover hf T
  refine ⟨N,?_⟩
  intro X Y
  obtain ⟨t,ht,hx,he⟩ := hN N (Nat.le_refl _) X Y
    ((List.range T).map fun i => (run s i).pos) (by simp)
  refine ⟨t,?_,ht,hx⟩
  apply Nat.le_of_not_gt
  intro hl
  exact he (List.mem_map.mpr ⟨t,List.mem_range.mpr hl,rfl⟩)

end LangtonsAnt.Mouth.Pocket.Ten
