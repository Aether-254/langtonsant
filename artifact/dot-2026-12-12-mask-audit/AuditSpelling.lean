import AuditPair

/-!
# Repeated and empty spellings, and simultaneous phase rotations
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit

/-- Both supplied words start at the same departure and both may be
    repetitions. A realization still requires finite initial ink. -/
def Pair (l w : List Bool) :=
  0<l.length ∧ 0<w.length ∧
    ∃ v U, View.Legit v ∧ Pattern v U l ∧ Timed v.s U w

def checkPair (l w : List Bool) :=
  valid w && Gauge.extract (shrink w)==shrink l

variable {l w : List Bool}

theorem pair_iff : Pair l w ↔ Joint l (shrink w) := by
  simp only [Pair,Joint,root_timed]
  exact ⟨fun h => ⟨h.1,shrink_primitive h.2.1,h.2.2⟩,
    fun h => ⟨h.1,(shrink_size _).mp h.2.1.1,h.2.2⟩⟩

theorem check_iff : checkPair l w=true ↔ Pair l w := by
  rw [pair_iff,Gauge.joint,root_written]
  simp only [checkPair,Bool.and_eq_true,valid_iff,beq_iff_eq]

theorem compare (l w : List Bool) : checkPair l w=test l (shrink w) :=
  Bool.eq_iff_iff.mpr (check_iff.trans (pair_iff.trans test_iff.symm))

theorem repeat_mask (l w : List Bool) : checkPair (shrink l) w=checkPair l w := by
  rw [compare,compare]
  exact Bool.eq_iff_iff.mpr (test_iff.trans (joint_shrink.trans test_iff.symm))

theorem rotations (h : test l w=true) (i j : Nat) :
    test (reroot l i) (reroot w j)=true ↔ i%(shrink l).length=j%(shrink l).length :=
  test_iff.trans (Gauge.shifted (test_iff.mp h) i j)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.pair_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.check_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.compare
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.repeat_mask
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.rotations
