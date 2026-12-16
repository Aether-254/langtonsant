import GaugeWheel

/-!
# Finite consistency and primitive read roots are independent checks
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit

open RootWord

def valid (w : List Bool) :=
  decide (0<w.length) && checkConsistentWord w.length (atBit w)

def prime (w : List Bool) := decide (0<w.length) && rootLen w==w.length

/-- Any exact nonempty spelling, not necessarily primitive. -/
def Written (w : List Bool) :=
  0<w.length ∧ ∃ s : State, FiniteSupport s.board ∧ ∃ U, Timed s U w

variable {s : State} {w : List Bool} {U : Nat}

theorem prime_iff : prime w=true ↔ Primitive w := by
  simp only [prime,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨fun h => (root_eq_iff h.1).mp h.2,fun h => ⟨h.1,(root_eq_iff h.1).mpr h⟩⟩

theorem motion (hw : 0<w.length) (ht : Timed s U w) :
    ∃ a, HighwayFrom s U w.length a := by
  have hr : LeastReadPeriod (rootLen w) (readColor (run s U)) := by
    have he : readColor (run s U)=atBit w := funext fun i => (read_at s U i).trans (ht i)
    rw [he]
    exact root_least hw
  obtain ⟨a,ha⟩ := (root_spectrum hr _).2.2.mpr (root_dvd hw)
  refine ⟨a,fun n hn => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_assoc,run_add s U,run_add s U]
  exact ha j (Nat.zero_le _)

theorem valid_iff : valid w=true ↔ Written w := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq,checkConsistentWord_iff]
  constructor
  · rintro ⟨hp,hc⟩
    obtain ⟨s,hs,_,hr⟩ := hc.realizable hp
    refine ⟨hp,s,hs,0,fun n => ?_⟩
    rw [Nat.zero_add,hr]
    exact (cyclic w).mod_eq n
  rintro ⟨hp,s,hs,U,ht⟩
  obtain ⟨a,ha⟩ := motion hp ht
  exact ⟨hp,(periodic_tail_consistent_at_start hs hp ha).congr (fun n _ => ht n)⟩

theorem inputs : Gauge.Realizable w ↔ prime w=true ∧ valid w=true := by
  rw [prime_iff,valid_iff]
  exact ⟨fun h => ⟨h.1,h.1.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem root_timed : Timed s U (shrink w) ↔ Timed s U w := by
  unfold Timed
  rw [shrink_bits]

theorem root_written : Gauge.Realizable (shrink w) ↔ Written w := by
  simp only [Gauge.Realizable,Written,root_timed]
  exact ⟨fun h => ⟨(shrink_size _).mp h.1.1,h.2⟩,fun h => ⟨shrink_primitive h.1,h.2⟩⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.prime_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.motion
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.valid_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.inputs
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.root_timed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit.root_written
