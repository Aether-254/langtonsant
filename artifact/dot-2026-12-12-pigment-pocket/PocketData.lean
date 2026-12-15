import PocketFinal

/-!
# Four small boxes: finite geometric evidence

Here and only here the finite comparisons are reduced. All are kernel
proofs about the actual phase masks and poses. Neither a geometric
estimate nor a sampled dynamical experiment supplies an axiom.
-/
namespace LangtonsAnt.Pigment.Pocket
open Dial Fuse Meter SpanRay
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private instance (a : Edge) (i : Fin 104) : Decidable (bounds a i) := by
  unfold bounds;infer_instance

private instance (R : Nat) (a : Edge) (i : Fin 104) : Decidable (payable R a i) := by
  unfold payable;infer_instance

private instance (p : Point) (u : Fin 104 × Fin 104) : Decidable (Handoff p u) := by
  unfold Handoff;infer_instance

theorem capacities : CapacityOK := by
  unfold CapacityOK
  decide +kernel

theorem corners : CornerOK := by
  unfold CornerOK
  decide +kernel

theorem rates : RateOK := by
  unfold RateOK
  decide +kernel

theorem relays : RelayOK := by
  unfold RelayOK
  decide +kernel

theorem targets : TargetOK := by
  unfold TargetOK
  decide +kernel

theorem plan : Plan := ⟨capacities,corners,rates,relays⟩

theorem sharp (R n : Nat) :
    (SpanRay.ColorJudge Immediate R n ↔ budget R≤n) ∧
    (SpanRay.PoseJudge Immediate R n ↔ budget R≤n) :=
  cutoff plan targets (fun _ => Iff.rfl)

#print axioms capacities
#print axioms corners
#print axioms rates
#print axioms relays
#print axioms targets
#print axioms plan
#print axioms sharp
end LangtonsAnt.Pigment.Pocket
