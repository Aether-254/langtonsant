import TilesPort

/-!
# A self-contained bounded kernel check of both tile interfaces
-/
namespace LangtonsAnt.Pigment.Tiles
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked : Facts := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms checked
end LangtonsAnt.Pigment.Tiles
