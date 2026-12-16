import LumenShape

/-! # Finite one-mark latch and contact audit -/
namespace LangtonsAnt.Pigment.Lumen
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
theorem checked : Probe := by decide +kernel
#print axioms checked
end LangtonsAnt.Pigment.Lumen
