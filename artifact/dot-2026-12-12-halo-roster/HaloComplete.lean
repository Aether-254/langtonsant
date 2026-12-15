import HaloRoster

namespace LangtonsAnt.MidPeriod

/-- To extend the short-period classification to P<148 it is enough
to verify the narrow-width conclusion in just three two-cell cases. -/
theorem period_below_148_of_three_spans
    (h136 : DriftSpanBound 136 2) (h140 : DriftSpanBound 140 2)
    (h144 : DriftSpanBound 144 2)
    {s : State} {T P : Nat} {v : Point} (hf : FiniteSupport s.board)
    (hp : 0<P) (hP : P<148) (h : HighwayFrom s T P v) :
    P=104 ∧ EventuallyStandard s := by
  rcases halo_roster_below_148 hf hp hP h with hstd|⟨hd,hits⟩
  · exact hstd
  have hs : DriftSpanBound P 2 := by
    rcases hits with rfl|rfl|rfl
    · exact h136
    · exact h140
    · exact h144
  obtain ⟨U,z,hz,hu⟩ := diagonal_captured hs (by omega) (by decide) hd hf h
  have hdiv := hu.1.period_dvd_of_diagonal104 hz h
  exact ⟨by omega,⟨U,z,hz,hu⟩⟩

theorem read_period_below_148_of_three_spans
    (h136 : DriftSpanBound 136 2) (h140 : DriftSpanBound 140 2)
    (h144 : DriftSpanBound 144 2)
    {s : State} {T P : Nat} (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<148)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n) :
    P=104 ∧ EventuallyStandard s := by
  obtain ⟨v,hv⟩ := highwayFrom_iff_reads.2 h
  exact period_below_148_of_three_spans h136 h140 h144 hf hp hP hv

theorem consistent_period_below_148_of_three_spans
    (h136 : DriftSpanBound 136 2) (h140 : DriftSpanBound 140 2)
    (h144 : DriftSpanBound 144 2)
    {P : Nat} {w : Nat→Bool} (h : ConsistentWord P w) (hP : P<148) : P=104 := by
  obtain ⟨s,hf,hh,_⟩ := h.realizable h.period_pos
  exact (period_below_148_of_three_spans h136 h140 h144 hf h.period_pos hP hh).1

#print axioms period_below_148_of_three_spans
#print axioms read_period_below_148_of_three_spans
#print axioms consistent_period_below_148_of_three_spans
end LangtonsAnt.MidPeriod
