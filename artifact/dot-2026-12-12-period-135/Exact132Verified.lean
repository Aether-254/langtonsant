import Exact132Reduction
import TwinChecked
import WideTwinBridge
import W132FourteenAllJobs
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

theorem exact132_checked_span : DriftSpanBound 132 2 := by
  intro w hc hd
  have hu := width132_w16_of_twin checked_early_marks
    (WideSight.Work.accept WideSight.root_good2) TwinWall.lower_checked hc hd
  have h14 : WideExact132W14.verify WideChart.data 11 start = true := by
    rw [← ChartWork.exact132W14_eq]
    exact ChartWork.Work.accept ChartWork.root_132W14_good0
  exact width132_of_narrow_checks checked_early_marks
    (WideSight.Work.accept WideSight.root_good2) wide_checked_top_cover h14 hc hd hu

theorem physical_period_below_136 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<136)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s :=
  physical_period_below_136_of_exact132 exact132_checked_span hf hp hP h

theorem read_period_below_136 {s : State} {T P : Nat}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<136)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n) : P=104 ∧ EventuallyStandard s :=
  read_period_below_136_of_exact132 exact132_checked_span hf hp hP h

theorem consistent_period_below_136 {P : Nat} {w : Nat→Bool}
    (h : ConsistentWord P w) (hP : P<136) : P=104 :=
  consistent_period_below_136_of_exact132 exact132_checked_span h hP

#print axioms exact132_checked_span
#print axioms physical_period_below_136
#print axioms read_period_below_136
#print axioms consistent_period_below_136
end LangtonsAnt.MidPeriod
