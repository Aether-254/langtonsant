import GateWindow

/-!
# The universal classification target as a purely geometric condition on valid words
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

open Track.Spindle

/-- All positive consistency witnesses have a standard two-lap
    projection. This is an unbounded assertion, not an algorithm. -/
def Geometry : Prop := ∀ w : List Bool,
  checkConsistentWord w.length (atBit w)=true → (scan (project w)).isSome=true

theorem geometry :
    Geometry ↔ ∀ l, Occurs l ↔ Standard l := by
  constructor
  · intro hg l
    refine ⟨?_,occurs⟩
    intro ho
    obtain ⟨z,k,hz⟩ := occurs_iff.mp ho
    let w := label (shrink l) z k
    have hj : Joint l w := joint_iff.mpr ⟨z,k,hz,rfl⟩
    have hv : checkConsistentWord w.length (atBit w)=true :=
      (raw w).trans (Audit.inputs.mp (Gauge.realizable hj)).2
    have hs := (scans _).mp (hg w hv)
    unfold Standard at hs
    unfold Standard
    rw [same_profile] at hs
    rw [←Gauge.root hj]
    exact hs
  intro ha w hw
  have hp := pair.mp ((raw w).symm.trans hw)
  obtain ⟨hl,_,v,T,hv,h,_⟩ := hp
  exact (scans _).mpr ((ha _).mp ⟨hl,v,T,hv,h⟩)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.geometry
