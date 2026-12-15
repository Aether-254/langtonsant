import ParallaxExact

/-!
# Finite evidence for the count frontier

The 104 entries check either the actual tail-mask size plus one or
a return to the start in at most 92 steps. Two nonreturning phases
give the radius-five and radius-six examples. The radius-four
example was checked independently in CompassData.
-/
namespace LangtonsAnt.Pigment.Parallax
open Compass Meter
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem accounted : Account := by
  unfold Account
  decide +kernel

theorem witnesses : Examples := by
  unfold Examples Last
  decide +kernel

theorem decision (R C : Nat) :
    (Motion Immediate R C (Pocket.budget R) ↔ possible R C) ∧
    ((∃ m, Motion Immediate R C m) ↔ possible R C) ∧
    (Full Immediate R C ↔ possible R C) :=
  criterion accounted witnesses (fun _ => Iff.rfl)

#print axioms accounted
#print axioms witnesses
#print axioms decision
end LangtonsAnt.Pigment.Parallax
