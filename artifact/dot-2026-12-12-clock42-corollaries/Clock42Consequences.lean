import Period116Verified

namespace LangtonsAnt.Period104Certified

theorem axial_drift_below_168 (clock : Clock42)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<168)
    (h : HighwayFrom s T P v) (hv : v.1=0 ∨ v.2=0) :
    TwoCellAxialDrift v := by
  have hs := clock hf h
  obtain ⟨hpos,hdir⟩ := h T (Nat.le_refl _)
  have hpar := (axisParity_run s (T+P)).trans (axisParity_run s T).symm
  unfold axisParity weight at hpar
  rw [hpos,hdir] at hpar
  simp only at hpar
  have hz := h.drift_ne_zero hp
  have hn : v.1≠0 ∨ v.2≠0 := by
    by_cases h₁ : v.1=0
    · exact .inr (fun h₂ => hz (Prod.ext h₁ h₂))
    · exact .inl h₁
  unfold TwoCellAxialDrift
  omega

theorem axial_period_cases_below_168 (clock : Clock42)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<168)
    (h : HighwayFrom s T P v) (hv : v.1=0 ∨ v.2=0) :
    P=148 ∨ P=156 ∨ P=164 := by
  have ht := axial_drift_below_168 clock hf hp hP h hv
  have hm := (periodic_tail_twoCellAxial_mod_eight hf hp ht h).1
  have hl := h.axial_period_ge_148 hf hp hv
  omega

theorem nonstandard_reads_ge_120_of_clock (clock : Clock42)
    {s : State} {T P : Nat} (hf : FiniteSupport s.board) (hp : 0<P)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n) (hn : ¬EventuallyStandard s) :
    120≤P := by
  obtain ⟨v,hv⟩ := highwayFrom_iff_reads.2 h
  exact nonstandard_period_ge_120 clock hf hp hv hn

#print axioms axial_drift_below_168
#print axioms axial_period_cases_below_168
#print axioms nonstandard_reads_ge_120_of_clock

end LangtonsAnt.Period104Certified
