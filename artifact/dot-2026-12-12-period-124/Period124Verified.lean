import Period124Bridge
import SightSpan

namespace LangtonsAnt.Period104Certified

theorem checked_band124 (P : Nat) (hP : P≤124) : DiagonalSpanBound P :=
  fun {w} h hd => RankPorts.sight_layerWidth_le_thirteen (w:=w) hP h hd

theorem translation_cases_124 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤124) (h : HighwayFrom s T P v) :
    (P=104 ∧ EventuallyStandard s) ∨
      ((P=114 ∨ P=118 ∨ P=122) ∧ v.1≠0 ∧ v.2≠0 ∧ ThreeComponentDrift v) :=
  short_period_cases_of_span124 checked_band124 hf hp hP h

theorem diagonal_translation_124 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤124) (hd : DiagonalDrift v)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s := by
  rcases translation_cases_124 hf hp hP h with h₁|h₂
  · exact h₁
  · have he := h₂.2.2.2
    unfold ThreeComponentDrift DiagonalDrift at *
    omega

theorem read_period_cases_124 {s : State} {T P : Nat}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤124)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n) :
    (P=104 ∧ EventuallyStandard s) ∨ P=114 ∨ P=118 ∨ P=122 := by
  obtain ⟨v,hv⟩ := highwayFrom_iff_reads.2 h
  rcases translation_cases_124 hf hp hP hv with h₁|h₂
  · exact .inl h₁
  · exact .inr h₂.1

theorem consistent_period_cases_124 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hP : P≤124) : P=104 ∨ P=114 ∨ P=118 ∨ P=122 := by
  obtain ⟨s,hf,hh,_⟩ := h.realizable h.period_pos
  rcases translation_cases_124 hf h.period_pos hP hh with h₁|h₂
  · exact .inl h₁.1
  · exact .inr h₂.1

theorem nonstandard_period_ge_126_assuming_clock (clock : Clock42)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (h : HighwayFrom s T P v)
    (hn : ¬EventuallyStandard s) : 126≤P :=
  nonstandard_period_ge_126_of_clock checked_band124 clock hf hp h hn

#print axioms checked_band124
#print axioms translation_cases_124
#print axioms diagonal_translation_124
#print axioms read_period_cases_124
#print axioms consistent_period_cases_124
#print axioms nonstandard_period_ge_126_assuming_clock

end LangtonsAnt.Period104Certified
