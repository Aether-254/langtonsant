import AxialPeriod168

namespace LangtonsAnt

private theorem drift_parity_of_axis {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (ha : v.1=0 ∨ v.2=0) :
    v.1%2=0 ∧ v.2%2=0 := by
  obtain ⟨hpos,hdir⟩ := h T (Nat.le_refl _)
  have hpar := (axisParity_run s (T+P)).trans (axisParity_run s T).symm
  unfold axisParity weight at hpar
  rw [hpos,hdir] at hpar
  simp only at hpar
  rcases ha with hx|hy
  · rw [hx] at hpar ⊢
    omega
  · rw [hy] at hpar ⊢
    omega

private theorem rotate_even_fst {v : Point}
    (hv : v.1%2=0 ∧ v.2%2=0) (r : Direction) : (rotatePoint r v).1%2=0 := by
  cases r <;> simp only [rotatePoint] <;> omega

theorem HighwayFrom.axial_period_mod_four {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P)
    (ha : v.1=0 ∨ v.2=0) : P%4=0 := by
  apply TwoCellDiagonal.period_mod_four_of_driftX_even (periodic_tail_consistent_at_start hf hp h)
  rw [UnitDiagonal.wordDrift_of_highway h]
  exact rotate_even_fst (drift_parity_of_axis h ha) _

private theorem first_index {P : Nat} (h : 168≤P) (hP : P<172) (hm : P%4=0) : P=168 := by
  omega

private theorem signed_four {x y : Int}
    (ha : x=0 ∨ y=0) (hn : x≠0 ∨ y≠0) (hx : x%2=0) (hy : y%2=0)
    (h : max x.natAbs y.natAbs ≤ 4)
    (hn2 : ¬ (((x=2 ∨ x= -2) ∧ y=0) ∨ (x=0 ∧ (y=2 ∨ y= -2)))) :
    (x=4 ∧ y=0) ∨ (x= -4 ∧ y=0) ∨ (x=0 ∧ y=4) ∨ (x=0 ∧ y= -4) := by
  omega

theorem HighwayFrom.axial_front_below_172 {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<172)
    (ha : v.1=0 ∨ v.2=0) :
    P=168 ∧ (v=(4,0) ∨ v=(-4,0) ∨ v=(0,4) ∨ v=(0,-4)) := by
  have he := first_index (h.axial_period_ge_168 hf hp ha) hP (h.axial_period_mod_four hf hp ha)
  have hcap0 := Period104Certified.clock42_checked hf h
  have hcap : max v.1.natAbs v.2.natAbs ≤ 4 := by omega
  have hn : v.1≠0 ∨ v.2≠0 := by
    by_cases h₁ : v.1=0
    · exact .inr (fun h₂ => h.drift_ne_zero hp (Prod.ext h₁ h₂))
    · exact .inl h₁
  have hn2 : ¬ TwoCellAxialDrift v := fun hv =>
    (Nat.not_le_of_gt hP) (h.twoCellAxial_period_ge_172 hf hp hv)
  have hv := drift_parity_of_axis h ha
  unfold TwoCellAxialDrift at hn2
  have h4 := signed_four ha hn hv.1 hv.2 hcap hn2
  refine ⟨he,?_⟩
  rcases h4 with ⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩
  · exact .inl (Prod.ext hx hy)
  · exact .inr (.inl (Prod.ext hx hy))
  · exact .inr (.inr (.inl (Prod.ext hx hy)))
  · exact .inr (.inr (.inr (Prod.ext hx hy)))

#print axioms HighwayFrom.axial_period_mod_four
#print axioms HighwayFrom.axial_front_below_172
end LangtonsAnt
