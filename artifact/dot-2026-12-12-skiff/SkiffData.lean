import SkiffTrace

/-! # The fixed 255-step receiver, contacts and seal -/
namespace LangtonsAnt.Pigment.Skiff
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
theorem checked : Probe := by decide +kernel
#print axioms checked
end LangtonsAnt.Pigment.Skiff
