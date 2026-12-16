import AuditBlock

/-!
# Direct ordered-pair testing without enumerating record seeds
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit

/-- Require the read word to be the primitive ordered root.
    The spelling of the record mask may be repeated. -/
def test (l w : List Bool) :=
  prime w && valid w && Gauge.extract w==shrink l

/-- Return the unique primitive mask for a realizable primitive read word. -/
def inferMask (w : List Bool) :=
  if prime w && valid w then some (Gauge.extract w) else none

variable {l m w : List Bool}

theorem test_iff : test l w=true ↔ Joint l w := by
  rw [Gauge.joint,inputs]
  simp only [test,Bool.and_eq_true,beq_iff_eq]

theorem delayed : test l w=true ↔ LateJoint l w := test_iff.trans late_joint_iff.symm

theorem agrees (l w : List Bool) : test l w=recognizes l w :=
  Bool.eq_iff_iff.mpr (test_iff.trans recognizes_iff.symm)

theorem infer_iff : inferMask w=some m ↔ Primitive m ∧ Joint m w := by
  constructor
  · intro h
    unfold inferMask at h
    split at h
    · next hv =>
      have hr := inputs.mpr (by rwa [Bool.and_eq_true] at hv)
      obtain rfl := Option.some.inj h
      exact ⟨Gauge.primitive hr.1,Gauge.primitive_mask hr⟩
    contradiction
  rintro ⟨hm,h⟩
  have hv : (prime w && valid w)=true := by rw [Bool.and_eq_true];exact inputs.mp (Gauge.realizable h)
  simp only [inferMask,hv,ite_true,Gauge.root h,shrink_fixed hm]

theorem absent : inferMask w=none ↔ ¬Gauge.Realizable w := by
  rw [inputs]
  simp [inferMask]

theorem infer_literal : inferMask w=some (shrink l) ↔ Joint l w := by
  rw [infer_iff,joint_shrink]
  exact ⟨And.right,fun h => ⟨shrink_primitive h.1,h⟩⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.test_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.delayed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.agrees
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.infer_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.absent
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.infer_literal
