import GateRepeat

/-!
# Phase-exact literal standards and consistency fallback on nonstandard projections
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

variable {w : List Bool} {j : Nat}

theorem constructed (hj : j<104) (he : shrink w=Rapid.name j) :
    checkConsistentWord w.length (atBit w)=true ∧ scan (project w)=some j := by
  have hw : Gauge.Realizable (shrink w) := by
    rw [he];exact Gauge.realizable (Rapid.shifted j)
  have hv := Audit.valid_iff.mpr (Audit.root_written.mp hw)
  refine ⟨(raw w).trans hv,scan_exact.mpr ⟨hj,?_⟩⟩
  rw [←component hv,he,Gauge.root (Rapid.shifted j),shrink_fixed (prime.rerooted j)]

theorem complete (proof : Rapid.Lock) :
    checkConsistentWord w.length (atBit w)=true ∧ scan (project w)=some j ↔
      j<104 ∧ 0<w.length ∧ 104∣w.length ∧ w=turns w.length j := by
  constructor
  · rintro ⟨hv,hs⟩
    obtain ⟨hj,he⟩ := scan_exact.mp hs
    have hp := positive he
    have hd := multiple he
    rw [size] at hp hd
    exact ⟨hj,hp,hd,(compare proof hs).mp hv⟩
  rintro ⟨hj,hp,hd,he⟩
  exact constructed hj ((congrArg shrink he).trans (repeated hp hd j))

/-- A negative scan is inconclusive. The full check is retained for
    every such input. Only spelling equality is used on a positive scan. -/
def screen (w : List Bool) : Bool :=
  match scan (project w) with
  | some j => w==turns w.length j
  | none => checkConsistentWord w.length (atBit w)

theorem unaltered (h : scan (project w)=none) :
    screen w=checkConsistentWord w.length (atBit w) := by rw [screen,h]

theorem same (proof : Rapid.Lock) (w : List Bool) :
    screen w=checkConsistentWord w.length (atBit w) := by
  cases he : scan (project w) with
  | none => exact unaltered he
  | some j =>
    apply Bool.eq_iff_iff.mpr
    rw [screen,he,compare proof he]
    exact beq_iff_eq

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.constructed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.complete
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.unaltered
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.same
