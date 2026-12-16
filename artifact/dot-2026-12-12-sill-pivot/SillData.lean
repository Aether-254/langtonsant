import SillRay

/-! The finite part of the KITE boundary footprint. -/
namespace LangtonsAnt.Pigment.Sill
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

theorem checked : Probe := by decide +kernel

#print axioms checked
end LangtonsAnt.Pigment.Sill
