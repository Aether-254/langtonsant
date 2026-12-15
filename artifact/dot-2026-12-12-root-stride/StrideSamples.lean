import StrideColor

/-!
# Explicit sharpness tests

These execute the ant directly on three finite boards and their three-step prehistories.
-/

namespace LangtonsAnt.RangePower.Root.Stride

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem trial : Trial := by
  intro m hm hu
  rcases (show m=1 ∨ m=2 ∨ m=3 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem late_trial : LateTrial := by
  intro m hm hu
  rcases (show m=1 ∨ m=2 ∨ m=3 by omega) with rfl|rfl|rfl <;> decide +kernel

end LangtonsAnt.RangePower.Root.Stride
