import OrbitHit

/-!
# Complete literal decisions from a contact on arbitrary supplied masks
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

set_option Elab.async false

open Span.Ribbon
attribute [local irreducible] Rapid.name hit

variable {l w : List Bool} {r j : Nat}

theorem joint (proof : Plans) (hh : hit l r=true) :
    Joint l w ↔ scan l=some (phase r) ∧ w=Rapid.name (phase r) := by
  refine ⟨fun h => contact proof h hh,?_⟩
  rintro ⟨hs,he⟩
  rw [he]
  exact Rapid.supply hs

theorem occurrence (proof : Plans) (hh : hit l r=true) :
    Occurs l ↔ scan l=some (phase r) := by
  constructor
  · intro h
    obtain ⟨_,hw⟩ := has_name h
    exact (contact proof hw hh).1
  intro hs
  exact occurs ⟨_,scan_exact.mp hs⟩

theorem positions (proof : Plans) (h : Occurs l) :
    hit l r=true ↔ scan l=some (phase r) :=
  ⟨fun hh => (occurrence proof hh).mp h,accepts⟩

theorem residue (proof : Plans) (h : Occurs l) (hj : hit l j=true) :
    hit l r=true ↔ r%104=j%104 := by
  rw [positions proof h,(positions proof h).mp hj,Option.some.injEq]
  unfold phase;omega

theorem avoidance (proof : Plans) (h : Occurs l) (hn : ¬Standard l) (r : Nat) :
    hit l r=false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  exact hn ⟨_,scan_exact.mp ((positions proof h).mp hh)⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.joint
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.occurrence
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.positions
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.residue
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.avoidance
