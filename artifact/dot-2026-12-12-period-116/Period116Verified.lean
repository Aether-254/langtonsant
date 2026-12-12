import Period116Bridge
import BandSpan

namespace LangtonsAnt.Period104Certified

theorem checked_band116 (P : Nat) (hP : P≤116) : DiagonalSpanBound P :=
  fun {w} h hd => RankPorts.bounded_layerWidth_le_thirteen (w:=w) hP h hd

theorem short_translation_cases {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤116) (h : HighwayFrom s T P v) :
    (P=104 ∧ EventuallyStandard s) ∨
      (P=114 ∧ v.1≠0 ∧ v.2≠0 ∧ ThreeComponentDrift v) :=
  no_nonstandard_short_period_except_114 checked_band116 hf hp hP h

theorem short_diagonal_translation {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤116) (hd : DiagonalDrift v)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s := by
  rcases short_translation_cases hf hp hP h with h₁|h₂
  · exact h₁
  · have he := h₂.2.2.2
    unfold ThreeComponentDrift DiagonalDrift at *
    omega

theorem short_read_period_cases {s : State} {T P : Nat}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤116)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n) :
    (P=104 ∧ EventuallyStandard s) ∨ P=114 := by
  obtain ⟨v,hv⟩ := highwayFrom_iff_reads.2 h
  rcases short_translation_cases hf hp hP hv with h₁|h₂
  · exact .inl h₁
  · exact .inr h₂.1

theorem short_consistent_period_cases {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hP : P≤116) : P=104 ∨ P=114 := by
  obtain ⟨s,hf,hh,_⟩ := h.realizable h.period_pos
  rcases short_translation_cases hf h.period_pos hP hh with h₁|h₂
  · exact .inl h₁.1
  · exact .inr h₂.1

theorem nonstandard_period_ge_114 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (h : HighwayFrom s T P v)
    (hn : ¬EventuallyStandard s) : 114≤P := by
  by_cases hP : 114≤P
  · exact hP
  · rcases short_translation_cases hf hp (by omega : P≤116) h with h₁|h₂
    · exact (hn h₁.2).elim
    · omega

theorem nonstandard_read_period_ge_114 {s : State} {T P : Nat}
    (hf : FiniteSupport s.board) (hp : 0<P)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n)
    (hn : ¬EventuallyStandard s) : 114≤P := by
  obtain ⟨v,hv⟩ := highwayFrom_iff_reads.2 h
  exact nonstandard_period_ge_114 hf hp hv hn

theorem short_periods_of_clock42 (clock : Clock42) {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P≤116) (h : HighwayFrom s T P v) :
    P=104 ∧ EventuallyStandard s :=
  all_short_period_tails_of_clock checked_band116 clock hf hp hP h

theorem nonstandard_period_ge_120 (clock : Clock42)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (h : HighwayFrom s T P v)
    (hn : ¬EventuallyStandard s) : 120≤P :=
  nonstandard_period_ge_120_of_clock checked_band116 clock hf hp h hn

#print axioms checked_band116
#print axioms short_translation_cases
#print axioms short_diagonal_translation
#print axioms short_read_period_cases
#print axioms short_consistent_period_cases
#print axioms nonstandard_period_ge_114
#print axioms nonstandard_read_period_ge_114
#print axioms short_periods_of_clock42
#print axioms nonstandard_period_ge_120

end LangtonsAnt.Period104Certified
