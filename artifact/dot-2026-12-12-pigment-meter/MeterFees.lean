import MeterPrefix

namespace LangtonsAnt.Pigment.Meter
open Seal
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Certified query costs at the two minimum-ink offsets. -/
theorem known_fees :
    cost 12 80=11 ∧ cost 83 96=11 ∧ cost 83 95=10 ∧
      hue (12+5)≠hue (83+5) := by
  decide +kernel

#print axioms known_fees
end LangtonsAnt.Pigment.Meter
