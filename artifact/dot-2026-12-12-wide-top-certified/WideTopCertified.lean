import WideTopDone

namespace LangtonsAnt.RankPorts
open Packed WideSight

theorem wide_checked_shallow (s : Bool) : (Query.mk s true).verify 7 start=true := by
  cases s
  · exact Work.accept root_good1
  · exact Work.accept root_good0

theorem wide_checked_upper : (Query.mk true false).verify 13 start=true :=
  Work.accept root_good2

theorem wide_shallow_cover : Cover := by
  apply verified_cover _ wide_checked_shallow
  intro s
  cases s <;> decide +kernel

#print axioms wide_checked_shallow
#print axioms wide_checked_upper
#print axioms wide_shallow_cover
end LangtonsAnt.RankPorts
