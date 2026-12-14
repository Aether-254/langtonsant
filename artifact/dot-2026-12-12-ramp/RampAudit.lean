import RampPositions

namespace LangtonsAnt.Oblique
open Ramp

-- Sharp 1:8 step-loss slack: the boundary value is excluded.
example : Edge 7 8 104 0 := by constructor <;> decide
example : ¬ Edge 7 8 105 0 := by
  intro h
  have := h.span
  omega

-- In the lower sequence the first positive j admits nonzero
-- deficits only. These test the strict inequality, not realizability.
example : Edge 27 31 404 2 := by constructor <;> decide
example : ¬ Edge 27 31 404 0 := by
  intro h
  have := h.span
  omega

#print axioms Meridian.boundary
#print axioms Edge.guard
#print axioms Edge.pair
#print axioms Edge.exit_black
#print axioms Edge.motifs
#print axioms Ten.of_once
#print axioms Ten.word
#print axioms Edge.ten
#print axioms Tube.ramp_east
#print axioms Tube.ramp_pairs
#print axioms center
#print axioms upper
#print axioms lower
end LangtonsAnt.Oblique
