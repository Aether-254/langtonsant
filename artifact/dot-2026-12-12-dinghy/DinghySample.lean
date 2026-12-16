import DinghyTest

/-! # Single original-board kernel check -/
namespace LangtonsAnt.Pigment.Dinghy
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
theorem sample : Audit := by decide +kernel
#print axioms sample
end LangtonsAnt.Pigment.Dinghy
