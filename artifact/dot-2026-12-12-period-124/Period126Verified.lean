import Period124Verified
import Clock42Verified

namespace LangtonsAnt.Period104Certified

theorem nonstandard_period_at_least_126 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (h : HighwayFrom s T P v)
    (hn : ¬EventuallyStandard s) : 126≤P :=
  nonstandard_period_ge_126_assuming_clock clock42_checked hf hp h hn

theorem period_below_126 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<126)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s := by
  by_cases hs : EventuallyStandard s
  · refine ⟨?_,hs⟩
    obtain ⟨U,w,hw,hU⟩ := hs
    have hm := hU.1.period_dvd_of_diagonal104 hw h
    omega
  · have hl := nonstandard_period_at_least_126 hf hp h hs
    omega

theorem read_period_below_126 {s : State} {T P : Nat}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<126)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n) : P=104 ∧ EventuallyStandard s := by
  obtain ⟨v,hv⟩ := highwayFrom_iff_reads.2 h
  exact period_below_126 hf hp hP hv

theorem consistent_period_below_126 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hP : P<126) : P=104 := by
  obtain ⟨s,hf,hh,_⟩ := h.realizable h.period_pos
  exact (period_below_126 hf h.period_pos hP hh).1

#print axioms nonstandard_period_at_least_126
#print axioms period_below_126
#print axioms read_period_below_126
#print axioms consistent_period_below_126

end LangtonsAnt.Period104Certified
