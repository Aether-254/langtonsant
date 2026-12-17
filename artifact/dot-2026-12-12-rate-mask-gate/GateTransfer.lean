import GateMotion

/-!
# Consistency is realization with the projected mask and ordered primitive turn root
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

variable {w : List Bool} {j : Nat}

theorem component (h : Audit.valid w=true) :
    Gauge.extract (shrink w)=shrink (project w) := by
  have hw := Audit.valid_iff.mp h
  have hp := Audit.root_written.mpr hw
  have hb := replay (Gauge.produces hp)
  exact (Gauge.equal (by rw [Gauge.size];exact hp.1.1) (by rw [size];exact hw.1)).mpr hb.symm

theorem pair :
    Audit.valid w=true ↔ Joint (project w) (shrink w) := by
  rw [Gauge.joint,Audit.root_written,←Audit.valid_iff]
  exact ⟨fun h => ⟨h,component h⟩,And.left⟩

theorem raw (w : List Bool) :
    checkConsistentWord w.length (atBit w)=Audit.valid w := by
  cases w with
  | nil => rfl
  | cons b bs => simp [Audit.valid]

theorem root_test (proof : Rapid.Lock) (h : scan (project w)=some j) :
    checkConsistentWord w.length (atBit w)=true ↔ shrink w=Rapid.name j := by
  rw [raw,pair,Rapid.label_iff proof h]

theorem proposed (w : List Bool) :
    scan (project w)=scan (Gauge.profile w) := by rw [same_profile]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.component
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.pair
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.raw
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.root_test
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.proposed
