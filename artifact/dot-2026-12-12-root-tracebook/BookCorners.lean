import BookWitness

/-!
# Explicit one-exception witnesses

Only the listed sites are initially black. The proposed patch
contains all but one of the query times in each example.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem corners : Corners := by
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨[O],[O,(-1,0),(0,1)],by decide +kernel⟩
  · exact ⟨[(1,0),(0,1)],[O,(1,0),(1,1),(2,1),(0,1)],by decide +kernel⟩
  · exact ⟨[O,(-1,1),(-2,1)],
      [O,(-1,0),(-1,1),(-2,1),(-2,0),(-3,0),(0,1)],by decide +kernel⟩
  · exact ⟨[O,(-1,1),(-2,1),(-2,0)],
      [O,(-1,0),(-1,1),(-2,1),(-2,0),(-2,2),(-1,2),(-3,0),(-3,1)],by decide +kernel⟩

end LangtonsAnt.RangePower.Root.TraceBook
