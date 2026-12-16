import Exact132Reduction

namespace LangtonsAnt.MidPeriod

theorem physical_period_below_138_of_exact132_exact136
    (span132 : DriftSpanBound 132 2) (span136 : DriftSpanBound 136 2)
    {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<138)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s := by
  by_cases hsmall : P<136
  · exact physical_period_below_136_of_exact132 span132 hf hp hsmall h
  rcases translation_roster_below_138_checked hf hp hP h with hs|⟨hd,hn⟩
  · exact hs
  have h136 : P=136 := by omega
  subst P
  have hs := diagonal_captured span136 (by decide) (by decide) hd hf h
  obtain ⟨U,w,hw,hU⟩ := hs
  have hdiv := hU.1.period_dvd_of_diagonal104 hw h
  omega

theorem read_period_below_138_of_exact132_exact136
    (span132 : DriftSpanBound 132 2) (span136 : DriftSpanBound 136 2)
    {s : State} {T P : Nat}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<138)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n) : P=104 ∧ EventuallyStandard s := by
  obtain ⟨v,hv⟩ := highwayFrom_iff_reads.2 h
  exact physical_period_below_138_of_exact132_exact136 span132 span136 hf hp hP hv

theorem consistent_period_below_138_of_exact132_exact136
    (span132 : DriftSpanBound 132 2) (span136 : DriftSpanBound 136 2)
    {P : Nat} {w : Nat→Bool} (h : ConsistentWord P w) (hP : P<138) : P=104 := by
  obtain ⟨_,hf,ht,_⟩ := h.realizable h.period_pos
  exact (physical_period_below_138_of_exact132_exact136 span132 span136 hf h.period_pos hP ht).1

#print axioms physical_period_below_138_of_exact132_exact136
#print axioms read_period_below_138_of_exact132_exact136
#print axioms consistent_period_below_138_of_exact132_exact136
end LangtonsAnt.MidPeriod
