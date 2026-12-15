import CompassExact

/-!
# The short return table and the radius-four witness

All twelve small feasible offsets return quickly. At offset 68 the
mask fits radius four and the starting point is absent from the
complete tail zone. The pair costs seventeen black cells each.
-/
namespace LangtonsAnt.Pigment.Compass
open Fuse Meter
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem short_returns : ReturnPlan := by
  unfold ReturnPlan
  decide +kernel

theorem four : Four := by
  unfold Four Last
  decide +kernel

theorem threshold (R n : Nat) :
    (Blind Immediate R n ↔ R≤3 ∧ Pocket.budget R≤n) ∧
    (Counted Immediate R n ↔ R≤3 ∧ Pocket.budget R≤n) :=
  bound four short_returns (fun _ => Iff.rfl)

theorem infinite (R : Nat) : Whole Immediate R ↔ R≤3 :=
  whole four short_returns (fun _ => Iff.rfl)

#print axioms short_returns
#print axioms four
#print axioms threshold
#print axioms infinite
end LangtonsAnt.Pigment.Compass
