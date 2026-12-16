import Exact136SmallAllJobs
import Paired136ChartComplete
import Paired136CutBudgetBridge
import Exact132Verified
import Exact136Reduction

namespace LangtonsAnt.MidPeriod
open RankPorts Packed ChartWork
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private theorem truncated14 (s : Bool) :
    Paired136CutBudget.verify Paired136Spec.data 14 s 12 start=true := by
  rw [← Paired136CutBudget.plan_eq]
  cases s
  · exact Work.accept root_small136_good1
  · exact Work.accept root_small136_good0

private theorem truncated16 :
    Paired136CutBudget.verify Paired136Spec.data 16 true 11 start=true := by
  rw [← Paired136CutBudget.plan_eq]
  exact Work.accept root_small136_good2

theorem exact136_checked_span : DriftSpanBound 136 2 :=
  Paired136CutBudget.width136_of_14_and_16 Paired136Spec.certified_chart truncated14 truncated16

theorem physical_period_below_138 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<138)
    (h : HighwayFrom s T P v) : P=104 ∧ EventuallyStandard s :=
  physical_period_below_138_of_exact132_exact136 exact132_checked_span exact136_checked_span hf hp hP h

theorem read_period_below_138 {s : State} {T P : Nat}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<138)
    (h : ∀ n≥T, readColor s (n+P)=readColor s n) : P=104 ∧ EventuallyStandard s :=
  read_period_below_138_of_exact132_exact136 exact132_checked_span exact136_checked_span hf hp hP h

theorem consistent_period_below_138 {P : Nat} {w : Nat→Bool}
    (h : ConsistentWord P w) (hP : P<138) : P=104 :=
  consistent_period_below_138_of_exact132_exact136 exact132_checked_span exact136_checked_span h hP

#print axioms exact136_checked_span
#print axioms physical_period_below_138
#print axioms read_period_below_138
#print axioms consistent_period_below_138
end LangtonsAnt.MidPeriod
