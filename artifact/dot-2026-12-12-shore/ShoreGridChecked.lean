import ShoreGrid

namespace LangtonsAnt.OddTransit.Shore

set_option maxHeartbeats 1500000

theorem checked : Checked := by
  intro major alt
  cases major <;> cases alt <;> decide +kernel

end LangtonsAnt.OddTransit.Shore
