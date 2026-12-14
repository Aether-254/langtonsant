import CometCase0
import CometCase1
import CometCase2
import CometCase3
import CometSeam

namespace LangtonsAnt.OddTransit.Comet

theorem checked : Checked := by
  rintro ⟨x,y⟩
  cases x <;> cases y
  · exact seal_0
  · exact seal_1
  · exact seal_2
  · exact seal_3

end LangtonsAnt.OddTransit.Comet
