import ClassCounter

/-!
# Literal ordered read names for the reference marker
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid

/-- The phase shift is the same for the read word and the record mask. -/
def name (j : Nat) := reroot highwayWord j

theorem reads (i : Nat) : atBit highwayWord i=certifiedColor i := by
  rw [atBit,highwayWord_length];rfl

theorem word : Primitive highwayWord := by
  refine ⟨by rw [highwayWord_length];decide,cyclic _,?_⟩
  intro q hq hr
  rw [highwayWord_length]
  apply Nat.le_of_not_gt
  intro hlt
  apply blank_minimal_read_period _ hq hlt
  intro n
  rw [Nat.add_assoc,blank_standard.2,blank_standard.2,
    standardColor_eq_certifiedColor,standardColor_eq_certifiedColor,←reads,←reads,hr]

theorem named (j : Nat) : Primitive (name j) := word.rerooted j

theorem width (j : Nat) : (name j).length=104 := by
  rw [name,phase_size,highwayWord_length]

theorem color (j i : Nat) : atBit (name j) i=certifiedColor (j+i) := by
  rw [name,reroot_bits word.1]
  exact reads _

theorem reference : Joint base highwayWord := by
  let b : View := ⟨LangtonsAnt.blank,0,0,0,0⟩
  obtain ⟨N,_,hm⟩ := Span.standard_phase blank_standard 0 0 0 0
  refine ⟨prime.1,word,b,12080+104*N,fun _ hf => by contradiction,
    pattern_base.mpr ?_,?_⟩
  · intro i
    change Span.record LangtonsAnt.blank 0 0 0 0 _=true ↔ _
    rw [hm _ (by omega),Span.standardPulse,Span.standardPulse];omega
  intro i
  change readColor LangtonsAnt.blank _=_
  rw [Nat.add_assoc,blank_standard.2,standardColor_eq_certifiedColor,reads,
    certifiedColor,certifiedColor]
  rw [show (104*N+i)%104=i%104 by omega]

theorem shifted (j : Nat) : Joint (reroot base j) (name j) :=
  Gauge.shift reference j

theorem supply {l : List Bool} {j : Nat} (h : scan l=some j) :
    Joint l (name j) :=
  Gauge.exchange (shifted j) ((shrink_fixed (prime.rerooted j)).trans (scan_exact.mp h).2.symm)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.reads
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.word
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.named
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.width
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.color
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.reference
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.shifted
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.supply
