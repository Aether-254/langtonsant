import Period104Bridge
import NinePeriod
import AxialMinimum148

namespace LangtonsAnt.Period104Certified

def ThreeComponentDrift (v : Point) : Prop := v.1.natAbs=3 ∨ v.2.natAbs=3

theorem small_diagonal_or_114 {s : State} {P T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤116) (h : HighwayFrom s T P v) :
    DiagonalDrift v ∨ (P=114 ∧ v.1≠0 ∧ v.2≠0 ∧ ThreeComponentDrift v) := by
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

theorem no_nonstandard_short_period_except_114
    (band : ∀ P≤116, DiagonalSpanBound P)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤116) (h : HighwayFrom s T P v) :
    (P=104 ∧ EventuallyStandard s) ∨
      (P=114 ∧ v.1≠0 ∧ v.2≠0 ∧ ThreeComponentDrift v) := by
  rcases small_diagonal_or_114 hf hp hP h with hd|he
  · have hbig := h.seventy_six_le_period hf hp
    have hs := diagonal_standard_of_span (band P hP) hf (by omega) hd h
    left
    refine ⟨?_,hs⟩
    obtain ⟨U,w,hw,hU⟩ := hs
    have hp := hU.1.period_dvd_of_diagonal104 hw h
    omega
  · exact .inr he

def Clock42 : Prop :=
  ∀ {s : State} {T P : Nat} {v : Point},
    FiniteSupport s.board → HighwayFrom s T P v →
      42 * max v.1.natAbs v.2.natAbs ≤ P

theorem all_short_period_tails_of_clock
    (band : ∀ P≤116, DiagonalSpanBound P) (clock : Clock42)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤116) (h : HighwayFrom s T P v) :
    P=104 ∧ EventuallyStandard s := by
  rcases no_nonstandard_short_period_except_114 band hf hp hP h with hn|he
  · exact hn
  · have hc := clock hf h
    have he' := he.2.2.2
    unfold ThreeComponentDrift at he'
    omega

theorem nonstandard_period_ge_120_of_clock
    (band : ∀ P≤116, DiagonalSpanBound P) (clock : Clock42)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (h : HighwayFrom s T P v)
    (hn : ¬EventuallyStandard s) : 120≤P := by
  by_cases hP : P≤116
  · exact (hn (all_short_period_tails_of_clock band clock hf hp hP h).2).elim
  · by_cases hlarge : 120≤P
    · exact hlarge
    · have hc := clock hf h
      have hu : ¬UnitDiagonal.UnitDiagonalDrift v :=
        fun hv => UnitDiagonal.no_unit_diagonal_periodic_tail' hf hp hv h
      have hnx : v.1≠0 := fun he => (by
        have := h.axial_period_ge_148 hf hp (.inl he)
        omega)
      have hny : v.2≠0 := fun he => (by
        have := h.axial_period_ge_148 hf hp (.inr he)
        omega)
      have hx := h.x_clock
      have hy := h.y_clock
      unfold UnitDiagonal.UnitDiagonalDrift at hu
      omega

#print axioms small_diagonal_or_114
#print axioms no_nonstandard_short_period_except_114
#print axioms all_short_period_tails_of_clock
#print axioms nonstandard_period_ge_120_of_clock

end LangtonsAnt.Period104Certified
