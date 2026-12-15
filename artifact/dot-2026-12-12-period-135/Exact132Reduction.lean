import Exact128Verified
import WideExact132NarrowBridge

namespace LangtonsAnt.MidPeriod
open RankPorts

theorem physical_period_below_136_of_exact132
    (span132 : DriftSpanBound 132 2) {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<136)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s := by
  by_cases hsmall : P<132
  · exact physical_period_below_132 hf hp hsmall h
  rcases translation_roster_below_138_checked hf hp (by omega) h with hs|⟨hd,hn⟩
  · exact hs
  have h132 : P=132 := by omega
  subst P
  have hs := diagonal_captured span132 (by decide) (by decide) hd hf h
  obtain ⟨U,w,hw,hU⟩ := hs
  have hdiv := hU.1.period_dvd_of_diagonal104 hw h
  omega

theorem read_period_below_136_of_exact132
    (span132 : DriftSpanBound 132 2) {s : State} {T P : Nat}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<136)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n) : P=104 ∧ EventuallyStandard s := by
  obtain ⟨v,hv⟩ := highwayFrom_iff_reads.2 h
  exact physical_period_below_136_of_exact132 span132 hf hp hP hv

theorem consistent_period_below_136_of_exact132 (span132 : DriftSpanBound 132 2)
    {P : Nat} {w : Nat→Bool} (h : ConsistentWord P w) (hP : P<136) : P=104 := by
  obtain ⟨_,hf,ht,_⟩ := h.realizable h.period_pos
  exact (physical_period_below_136_of_exact132 span132 hf h.period_pos hP ht).1

#print axioms physical_period_below_136_of_exact132
#print axioms read_period_below_136_of_exact132
#print axioms consistent_period_below_136_of_exact132
end LangtonsAnt.MidPeriod
