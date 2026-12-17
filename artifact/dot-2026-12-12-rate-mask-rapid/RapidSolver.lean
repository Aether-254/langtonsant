import RapidRoster

/-!
# Drop-in fast paths preserving the exact returned data
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid

open Track.Spindle

/-- A failed phase comparison is *not* rejection. -/
def stream (l : List Bool) : Option (Nat × Nat) :=
  match scan l with
  | some j => some (key j,1)
  | none => Run.stream l

def names (l : List Bool) : List (List Bool) :=
  match scan l with
  | some j => [name j]
  | none => Run.reads l

theorem fallback {l : List Bool} (h : ¬Standard l) :
    stream l=Run.stream l ∧ names l=Run.reads l := by
  cases he : scan l with
  | none => simp [stream,names,he]
  | some j => exact (h ((scans l).mp (by rw [he];rfl))).elim

theorem same (proof : Lock) (l : List Bool) :
    stream l=Run.stream l ∧ names l=Run.reads l := by
  cases he : scan l with
  | none => simp [stream,names,he]
  | some j =>
    rw [stream,names,he]
    exact ⟨(streamed proof he).symm,(roster proof he).symm⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.fallback
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.same
