import Clock42Consequences
import AxisTenSpeed

namespace LangtonsAnt.Period104Certified

theorem clock42_checked : Clock42 := fun hf h => h.forty_two_mul_linf hf

theorem nonstandard_period_at_least_120 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (h : HighwayFrom s T P v)
    (hn : ¬EventuallyStandard s) : 120≤P :=
  nonstandard_period_ge_120 clock42_checked hf hp h hn

theorem period_below_120 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<120)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s := by
  by_cases hs : EventuallyStandard s
  · refine ⟨?_,hs⟩
    obtain ⟨U,w,hw,hU⟩ := hs
    have hm := hU.1.period_dvd_of_diagonal104 hw h
    omega
  · have hl := nonstandard_period_at_least_120 hf hp h hs
    omega

theorem read_period_below_120 {s : State} {T P : Nat}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<120)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n) : P=104 ∧ EventuallyStandard s := by
  obtain ⟨v,hv⟩ := highwayFrom_iff_reads.2 h
  exact period_below_120 hf hp hP hv

theorem consistent_period_below_120 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hP : P<120) : P=104 := by
  obtain ⟨s,hf,hh,_⟩ := h.realizable h.period_pos
  exact (period_below_120 hf h.period_pos hP hh).1

theorem axial_candidates_below_168 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<168)
    (h : HighwayFrom s T P v) (hv : v.1=0 ∨ v.2=0) :
    TwoCellAxialDrift v ∧ (P=148 ∨ P=156 ∨ P=164) :=
  ⟨axial_drift_below_168 clock42_checked hf hp hP h hv,
    axial_period_cases_below_168 clock42_checked hf hp hP h hv⟩

#print axioms clock42_checked
#print axioms nonstandard_period_at_least_120
#print axioms period_below_120
#print axioms read_period_below_120
#print axioms consistent_period_below_120
#print axioms axial_candidates_below_168

end LangtonsAnt.Period104Certified
