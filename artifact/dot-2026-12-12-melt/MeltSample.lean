import MeltTest

/-! # Check all 147 pre-record moves and the complete local receipt -/
namespace LangtonsAnt.Pigment.Melt
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
theorem sample : Audit := by decide +kernel
#print axioms sample
end LangtonsAnt.Pigment.Melt
