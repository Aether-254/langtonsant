import WideExact128Bridge
import One28AllJobs
import WideTopDone
import DeepChartCertified

namespace LangtonsAnt.MidPeriod
open RankPorts Packed
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private theorem checked_early_marks (s : Bool) :
    (WideSight.Query.mk s true).verify 7 start=true := by
  cases s
  · exact WideSight.Work.accept WideSight.root_good1
  · exact WideSight.Work.accept WideSight.root_good0

theorem exact128_checked_span : DriftSpanBound 128 2 := by
  intro w hc hd
  have hbot : WideExact128.verify WideChart.data 13 start = true := by
    rw [← ChartWork.exact128_eq]
    exact ChartWork.Work.accept ChartWork.root_128_good0
  exact width128_of_checks checked_early_marks
    (WideSight.Work.accept WideSight.root_good2) wide_checked_top_cover hbot hc hd

theorem physical_period_below_132 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<132)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s :=
  physical_period_below_132_of_exact128 exact128_checked_span hf hp hP h

theorem read_period_below_132 {s : State} {T P : Nat}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<132)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n) : P=104 ∧ EventuallyStandard s := by
  obtain ⟨_,hh⟩ := highwayFrom_iff_reads.2 h
  exact physical_period_below_132 hf hp hP hh

theorem consistent_period_below_132 {P : Nat} {w : Nat→Bool}
    (h : ConsistentWord P w) (hP : P<132) : P=104 := by
  obtain ⟨_,hf,ht,_⟩ := h.realizable h.period_pos
  exact (physical_period_below_132 hf h.period_pos hP ht).1

#print axioms exact128_checked_span
#print axioms physical_period_below_132
#print axioms read_period_below_132
#print axioms consistent_period_below_132

end LangtonsAnt.MidPeriod
