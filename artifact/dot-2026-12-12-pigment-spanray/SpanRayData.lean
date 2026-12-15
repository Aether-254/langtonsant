import SpanWitness

/-!
# Finite geometric certificate

Seven dominating corners cover the 104 start poses. Twenty-two
ray representatives satisfy the price inequalities at all corners.
Two explicit endpoints witness sharpness.
-/
namespace LangtonsAnt.Pigment.SpanRay
open Dial
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private instance (a : Edge) (i : Fin 104) : Decidable (bounds a i) := by
  unfold bounds;infer_instance

private instance (a : Edge) (i : Fin 104) : Decidable (timely a i) := by
  unfold timely;infer_instance

private instance (j : Fin 104) : Decidable (Leading j) := by
  unfold Leading;infer_instance

theorem corners : FrontOK := by
  unfold FrontOK
  decide +kernel

theorem rays : RaysOK := by
  unfold RaysOK
  decide +kernel

theorem markers : Markers := by
  unfold Markers
  decide +kernel

#print axioms corners
#print axioms rays
#print axioms markers
end LangtonsAnt.Pigment.SpanRay
