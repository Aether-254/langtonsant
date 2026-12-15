import Paired136ChartOnly

namespace LangtonsAnt.RankPorts.Paired136Spec
open Packed ChartWork

theorem certified_chart (s : Bool) : Paired136Chart.CoverSide data s := by
  apply Paired136Chart.verified
  · cases s <;> decide +kernel
  · rw [← chart_eq]
    cases s
    · exact Work.accept paired_good1
    · exact Work.accept paired_good0
#print axioms certified_chart
end LangtonsAnt.RankPorts.Paired136Spec
