import DockTail

/-!
# The four possible protected immediate launches

Phases here are relative to Seal.hue, i.e. add two for the
project's phase-zero read convention. No transient is allowed.
-/
namespace LangtonsAnt.Pigment.Dock
open Dial Fuse
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

theorem candidate :
    Guard 78 ∧ point 78=(1,1) ∧ dir 78=.east ∧ (mask 78).length=13 := by
  decide +kernel

theorem others :
    (mask 0).length=14 ∧ (mask 75).length=15 ∧ (mask 77).length=14 := by
  decide +kernel

theorem catalogue :
    ∀ i : Fin 104, Guard i ↔ i=0 ∨ i=75 ∨ i=77 ∨ i=78 := by
  decide +kernel

#print axioms candidate
#print axioms others
#print axioms catalogue
end LangtonsAnt.Pigment.Dock
