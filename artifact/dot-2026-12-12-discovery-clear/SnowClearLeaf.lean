import SnowClearCorner

/-!
# Strict fixed leaf after the known opening

This single rejection starts after the first four queries. Thus
35 checked future queries suffice at every horizon ≥39. In
particular this is not an attempted rejection at horizon 35.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Glaze.Clear
open Survey

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 4096 in
theorem checked35 : Closed 35 := by
  unfold Closed
  decide +kernel

#print axioms checked35
end LangtonsAnt.Oblique.Clock.Snow.Glaze.Clear
