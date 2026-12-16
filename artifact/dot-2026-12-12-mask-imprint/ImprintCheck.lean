import ImprintProfile

/-!
# Replacing the historical terminal check on every first circuit of a normalized mask
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint

/-- Use just the first P reads of the certified vertex, shifted to the
    physical stamp phase, and then two laps of pure geometry. -/
def replay (m : List Bool) (z k : Nat) :=
  agrees m (reroot (panel (body m z) (tick (half m.length) k)) (stampAt m k))

variable {l m : List Bool} {z k : Nat}

theorem replay_iff (hm : Primitive m) (hc : Circuit (advance m) z k) :
    replay m z k=true ↔ Stamp m z k := by
  rw [replay,←first_chunk hc]
  exact agrees_iff hm hc

theorem exact_check (hc : Circuit (advance (shrink l)) z k) :
    replay (shrink l) z k=true ↔ Stamp (shrink l) z k :=
  replay_iff (shrink_primitive ((shrink_size _).mp (positive hc))) hc

theorem replacement :
    Accept (shrink l) z k ↔ Circuit (advance (shrink l)) z k ∧ replay (shrink l) z k=true :=
  ⟨fun h => ⟨h.1,(exact_check h.1).mpr h.2⟩,fun h => ⟨h.1,(exact_check h.1).mp h.2⟩⟩

theorem exactly (hc : Circuit (advance (shrink l)) z k) :
    replay (shrink l) z k=
      ((shrink l).contains true &&
        seen (boxed (ticket (shrink l) z)) (shrink l) (anchor (shrink l))
          (tick (half (shrink l).length) k)) := by
  apply Bool.eq_iff_iff.mpr
  rw [exact_check hc,Stamp,Bool.and_eq_true,List.contains_iff_mem]

theorem occurs :
    Occurs l ↔ ∃ z k, Circuit (advance (shrink l)) z k ∧ replay (shrink l) z k=true := by
  simp only [Spindle.occurs_iff,replacement]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.replay_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.exact_check
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.replacement
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.exactly
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.occurs
