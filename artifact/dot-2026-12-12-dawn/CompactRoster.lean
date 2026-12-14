import DawnBridge

namespace LangtonsAnt.MidPeriod

/-- All still possible nonstandard periods below 138 are exact even-diagonal
candidates. A single common width certificate disposes of every one. -/
theorem physical_period_below_138_of_span
    (dawn : NoThreeEastThrough134)
    (wide : ∀ P≤136, DriftSpanBound P 2)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<138)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s := by
  rcases translation_roster_below_138_of_dawn dawn hf hp hP h with h₀|⟨hd,hm⟩
  · exact h₀
  · have hcap := diagonal_captured (wide P (by omega)) (by omega) (by omega) hd hf h
    obtain ⟨U,w,hw,hU⟩ := hcap
    have hdiv := hU.1.period_dvd_of_diagonal104 hw h
    exact ⟨by omega,⟨U,w,hw,hU⟩⟩

/-- The last width search can use an exact 136-step clock; it need not
replay the completed 128- and 132-step branches. -/
theorem physical_period_below_138_of_exact_span
    (dawn : NoThreeEastThrough134)
    (wide : ∀ P≤132, DriftSpanBound P 2)
    (last : DriftSpanBound 136 2)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<138)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s := by
  rcases translation_roster_below_138_of_dawn dawn hf hp hP h with h₀|⟨hd,hm⟩
  · exact h₀
  · have hb : DriftSpanBound P 2 := by
      rcases hm with he|he|he
      · apply wide P; omega
      · apply wide P; omega
      · subst P; exact last
    obtain ⟨U,w,hw,hU⟩ := diagonal_captured hb (by omega) (by omega) hd hf h
    have hdiv := hU.1.period_dvd_of_diagonal104 hw h
    exact ⟨by omega,⟨U,w,hw,hU⟩⟩

theorem read_period_below_138_of_span
    (dawn : NoThreeEastThrough134)
    (wide : ∀ P≤136, DriftSpanBound P 2)
    {s : State} {T P : Nat}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<138)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n) : P=104 ∧ EventuallyStandard s := by
  obtain ⟨v,hv⟩ := highwayFrom_iff_reads.2 h
  exact physical_period_below_138_of_span dawn wide hf hp hP hv

theorem consistent_period_below_138_of_span
    (dawn : NoThreeEastThrough134)
    (wide : ∀ P≤136, DriftSpanBound P 2)
    {P : Nat} {w : Nat → Bool} (h : ConsistentWord P w) (hP : P<138) : P=104 := by
  obtain ⟨s,hf,ht,_⟩ := h.realizable h.period_pos
  exact (physical_period_below_138_of_span dawn wide hf h.period_pos hP ht).1

#print axioms physical_period_below_138_of_span
#print axioms physical_period_below_138_of_exact_span
#print axioms read_period_below_138_of_span
#print axioms consistent_period_below_138_of_span
end LangtonsAnt.MidPeriod
