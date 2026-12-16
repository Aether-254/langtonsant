import AuditSpelling

/-!
# The canonical finite-support consistency witness and its eventual record phase
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit

def seedFor (w : List Bool) := wordRealization w.length (atBit w)

variable {l w : List Bool}

theorem read_seed (hv : valid w=true) :
    FiniteSupport (seedFor w).board ∧
    HighwayFrom (seedFor w) 0 w.length (wordDrift w.length (atBit w)) ∧
    Timed (seedFor w) 0 w := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq,checkConsistentWord_iff] at hv
  refine ⟨wordRealization_finite _ _,hv.2.realization_highway hv.1,fun n => ?_⟩
  rw [Nat.zero_add,seedFor,hv.2.realization_reads hv.1]
  exact (cyclic w).mod_eq n

theorem witness (hv : checkPair l w=true) :
    FiniteSupport (seedFor w).board ∧
    HighwayFrom (seedFor w) 0 w.length (wordDrift w.length (atBit w)) ∧
    Timed (seedFor w) 0 w ∧
    ∀ a b c d : Int, let v : View := ⟨seedFor w,a,b,c,d⟩
      ∃ N, ∀ n≥N, lamp v n=atBit l n := by
  have hw := pair_iff.mp (check_iff.mp hv)
  have hp := (check_iff.mp hv).2.1
  rw [checkPair,Bool.and_eq_true] at hv
  obtain ⟨hs,hh,ht⟩ := read_seed hv.1
  refine ⟨hs,hh,ht,fun a b c d => ?_⟩
  have he := Gauge.eventual (v:=⟨seedFor w,a,b,c,d⟩)
    (root_timed.mpr ht) (shrink_primitive hp)
  simpa only [Nat.zero_add,Gauge.exact_profile hw] using he

theorem minimal_seed (h : test l w=true) :
    Minimal (seedFor w) w.length ∧
    (seedFor w).dir=Direction.north := by
  have hr := Gauge.realizable (test_iff.mp h)
  have ht := (read_seed (inputs.mp hr).2).2.2
  refine ⟨ht.minimal hr.1,?_⟩
  change (wordTrace (repeatWord w.length (atBit w)) (w.length*(2*w.length))).2=.north
  have hc : ConsistentWord w.length (atBit w) := by
    have hh := (inputs.mp hr).2
    rw [valid,Bool.and_eq_true,checkConsistentWord_iff] at hh
    exact hh.2
  have aux (j : Nat) :
      (wordTrace (repeatWord w.length (atBit w)) (w.length*j)).2=.north := by
    induction j with
    | zero => rw [Nat.mul_zero];rfl
    | succ j ih =>
      rw [Nat.mul_succ,repeatWord_trace_period hc.1]
      exact ih
  exact aux _

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.read_seed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.witness
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.minimal_seed
