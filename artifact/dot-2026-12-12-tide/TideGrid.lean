import TideCheck

/-!
# Kernel reductions for all partial-occupancy deficits
-/
namespace LangtonsAnt.OddTransit.Tide

set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192

theorem checked : Checked := by
  rintro ⟨x,y⟩
  cases x <;> cases y <;> decide +kernel

end LangtonsAnt.OddTransit.Tide
