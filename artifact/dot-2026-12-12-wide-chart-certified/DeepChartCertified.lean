import DeepChartOnly

namespace LangtonsAnt.RankPorts
open Packed

theorem wide_deep_chart_alone : WideChart.verify WideChart.data 9 start=true := by
  rw [← ChartWork.chart_eq]
  exact ChartWork.Work.accept ChartWork.deep_chart_root_good

theorem wide_checked_top_cover : WideChart.TopCover WideChart.data :=
  WideChart.verified_top (by decide +kernel) wide_deep_chart_alone

#print axioms wide_deep_chart_alone
#print axioms wide_checked_top_cover
end LangtonsAnt.RankPorts
