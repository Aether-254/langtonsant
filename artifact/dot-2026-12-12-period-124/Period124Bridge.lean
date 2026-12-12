import Period116Bridge

namespace LangtonsAnt.Period104Certified

theorem small_diagonal_or_threeComponent {s : State} {P T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤124) (h : HighwayFrom s T P v) :
    DiagonalDrift v ∨ ((P=114 ∨ P=118 ∨ P=122) ∧ v.1≠0 ∧ v.2≠0 ∧ ThreeComponentDrift v) := by
  have hmax := h.thirty_eight_mul_linf hf
  have hu : ¬UnitDiagonal.UnitDiagonalDrift v :=
    fun hv => UnitDiagonal.no_unit_diagonal_periodic_tail' hf hp hv h
  have hn : ¬(v.1=0 ∨ v.2=0) := fun hv => (by
    have := h.axial_period_ge_148 hf hp hv
    omega)
  have hx := h.x_clock
  have hy := h.y_clock
  have hnx : v.1≠0 := fun hz => hn (.inl hz)
  have hny : v.2≠0 := fun hz => hn (.inr hz)
  unfold UnitDiagonal.UnitDiagonalDrift at hu
  unfold ThreeComponentDrift DiagonalDrift
  omega

theorem short_period_cases_of_span124
    (band : ∀ P≤124, DiagonalSpanBound P)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤124) (h : HighwayFrom s T P v) :
    (P=104 ∧ EventuallyStandard s) ∨
      ((P=114 ∨ P=118 ∨ P=122) ∧ v.1≠0 ∧ v.2≠0 ∧ ThreeComponentDrift v) := by
  rcases small_diagonal_or_threeComponent hf hp hP h with hd|he
  · have hbig := h.seventy_six_le_period hf hp
    have hs := diagonal_standard_of_span (band P hP) hf (by omega) hd h
    left
    refine ⟨?_,hs⟩
    obtain ⟨U,w,hw,hU⟩ := hs
    have hp := hU.1.period_dvd_of_diagonal104 hw h
    omega
  · exact .inr he


theorem nonstandard_period_ge_126_of_clock
    (band : ∀ P≤124, DiagonalSpanBound P) (clock : Clock42)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (h : HighwayFrom s T P v)
    (hn : ¬EventuallyStandard s) : 126≤P := by
  by_cases hP : P≤124
  · rcases short_period_cases_of_span124 band hf hp hP h with h₁|h₂
    · exact (hn h₁.2).elim
    · have hc := clock hf h
      have hV := h₂.2.2.2
      unfold ThreeComponentDrift at hV
      omega
  · have hx := h.x_clock
    omega

#print axioms small_diagonal_or_threeComponent
#print axioms short_period_cases_of_span124
#print axioms nonstandard_period_ge_126_of_clock

end LangtonsAnt.Period104Certified
