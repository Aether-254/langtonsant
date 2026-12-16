import TurnCycles

/-!
# Literal phase arithmetic and the obstruction to a half-rotation collision
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns

variable {m w : List Bool} {i j z k y : Nat}

theorem compose (hw : 0<w.length) (i j : Nat) :
    reroot (reroot w i) j=reroot w (i+j) := by
  change (List.range (reroot w i).length).map (fun n => atBit (reroot w i) (j+n))=
    (List.range w.length).map (fun n => atBit w (i+j+n))
  rw [phase_size,reroot_bits hw]
  apply List.map_congr_left
  intro n _
  exact congrArg (atBit w) (Nat.add_assoc _ _ _).symm

theorem reduce (w : List Bool) (i : Nat) : reroot w i=reroot w (i%w.length) := by
  unfold reroot
  apply List.map_congr_left
  intro n _
  rw [Nat.mod_add_mod]

theorem phase_same (hw : Primitive w) (i j : Nat) :
    reroot w i=reroot w j ↔ i%w.length=j%w.length := by
  rw [reduce w i,reduce w j]
  constructor
  · intro he
    by_cases h : i%w.length=j%w.length
    · exact h
    by_cases hu : i%w.length<j%w.length
    · exact (hw.different hu (Nat.mod_lt _ hw.1) he).elim
    exact (hw.different (by omega : j%w.length<i%w.length) (Nat.mod_lt _ hw.1) he.symm).elim
  exact congrArg (reroot w)

theorem phase_parity (hw : Primitive w) (he : 2∣w.length)
    (hh : reroot w i=reroot w j) : i%2=j%2 := by
  have ht := congrArg (fun n => n%2) ((phase_same hw i j).mp hh)
  rwa [Nat.mod_mod_of_dvd _ he,Nat.mod_mod_of_dvd _ he] at ht

theorem stride_even (p i : Nat) : tick p i%2=0 := by
  rw [tick,Nat.mul_assoc,Nat.mul_mod_right]

theorem even (hm : Primitive m) (hz : Accept m z k) (he : m.length%2=0) :
    Family m z k y ↔ Visit m z y := by
  rw [visit_iff hm hz]
  have hs : 2*half m.length=m.length := by rw [half,ite_eq_left he];omega
  unfold Family tick
  rw [hs]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.compose
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.reduce
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.phase_same
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.phase_parity
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.stride_even
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.even
