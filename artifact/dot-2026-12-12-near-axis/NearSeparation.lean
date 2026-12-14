import NearEscape

/-!
# Separation on every suffix, uniformly over strip offsets
-/

namespace LangtonsAnt.NearAxis

def level (a b : Int) (p : Point) := a*p.1+b*p.2

private theorem attained_min (f : Nat → Int) (B : Int) (hl : ∀ n, B ≤ f n) :
    ∃ i, ∀ j, f i ≤ f j := by
  suffices ∀ k : Nat, ∀ i, f i-B≤k → ∃ m, ∀ j, f m ≤ f j from
    this (f 0-B).toNat 0 (by omega)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hi
    by_cases h : ∀ j, f i ≤ f j
    · exact ⟨i,h⟩
    have he : ∃ j, f j < f i := by
      apply Classical.byContradiction
      intro hn
      exact h (fun j => Int.le_of_not_gt (fun hj => hn ⟨j,hj⟩))
    obtain ⟨j,hj⟩ := he
    have := hl j
    exact ih (f j-B).toNat (by omega) j (by omega)

/-- Two actual queries after any prescribed time certify the lower bound
simultaneously against every placement of a narrower strip. Their indices
are not ordered. No finite bound on waiting time is asserted. -/
theorem separation {s : State} (hf : FiniteSupport s.board) (a b : Int) (T : Nat) :
    ∃ i j, T≤i ∧ T≤j ∧
      level a b (run s i).pos + spread a b ≤ level a b (run s j).pos := by
  let f := fun n => level a b (run s (T+n)).pos
  apply Classical.byContradiction
  intro hn
  have h : ∀ i j, f j < f i + spread a b := by
    intro i j
    exact Int.lt_of_not_ge (fun he => hn ⟨T+i,T+j,by omega,by omega,he⟩)
  obtain ⟨i,hi⟩ := attained_min f (f 0-spread a b) (fun n => by have := h n 0;omega)
  have hw : InStrip a b (f i) (f i+spread a b-1) (run s T) := by
    intro t
    rw [←run_add]
    change f i ≤ f t ∧ f t ≤ f i+spread a b-1
    have := h i t
    exact ⟨hi t,by omega⟩
  have := strip_width (finiteSupport_run s hf T) hw
  omega

end LangtonsAnt.NearAxis
