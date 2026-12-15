import MeterPrefix

/-!
# Finite arithmetic for the eleven-cell threshold

Only one backward schedule is used. No claim about unbounded
trajectories is delegated to this finite computation.
-/
namespace LangtonsAnt.Pigment.Meter
open Seal
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem boundary : ∀ i : Fin 104,
    11≤cost i 100 ∧ (cost i 100≤11 → i.val=12 ∨ i.val=83) := by
  decide +kernel

theorem near : cost 78 99=11 ∧ hue (78+1)≠hue (12+1) ∧ hue (78+1)≠hue (83+1) := by
  decide +kernel

#print axioms boundary
#print axioms near
end LangtonsAnt.Pigment.Meter
