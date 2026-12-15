import FuseMinimal

/-!
# Cardinalities in the finite table of minimum initial masks

These counts concern the canonical read stream starting at the
specified pose and phase; the locator stripes are not counted.
-/
namespace LangtonsAnt.Pigment.Fuse
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem cardinal : ∀ i : Fin 104,
    11 ≤ (mask i).length ∧ (mask i).length ≤ 22 ∧
    ((mask i).length=11 ↔ i.val=12 ∨ i.val=83) ∧
    ((mask i).length=22 ↔ i.val=39) := by
  decide +kernel

#print axioms cardinal
end LangtonsAnt.Pigment.Fuse
