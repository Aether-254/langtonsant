import TwoCellDiagonalExtremal

/-!
# Coordinate footprint of the standard block

The strict northeast corner (5,4) is reached by the preceding block
but by no phase of this block. This distinction will put a persistent
black point far enough east to shorten the required frame to 18.
-/
namespace LangtonsAnt.Pigment.Frame
open TwoCellDiagonal

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cycle :
    wordPos stdHighwaySE 41=(7,2) ∧
    ∀ i : Fin 104, let p := wordPos stdHighwaySE i.val
      0≤p.1 ∧ p.1≤7 ∧ -3≤p.2 ∧ p.2≤4 ∧
      -1≤p.1+p.2 ∧ p.1+p.2≤9 ∧ (p.1<5 ∨ p.2<4) := by
  decide +kernel

#print axioms cycle
end LangtonsAnt.Pigment.Frame
