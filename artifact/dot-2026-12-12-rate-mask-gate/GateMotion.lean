import GateProject

/-!
# The second lap is exact for a repeated turn spelling, not just its primitive root
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

open Span RootWord Gauge

variable {v : View} {w l : List Bool} {U : Nat}

theorem oriented (ht : Timed v.s U w) (hw : 0<w.length)
    (hd : (run v.s U).dir=.east) (ha : Pattern v U l) (hl : 0<l.length) :
    atBit (project w)=atBit l := by
  rw [same_profile]
  obtain ⟨_,hh⟩ := Audit.motion hw ht
  obtain ⟨W,_,he,_⟩ := event_schedule hh v.a v.b v.c v.d
  have hp : ReadPeriod w.length (atBit l) := word_of_late ha hl (U:=W) he
  have hb : ReadPeriod w.length (atBit (profile w)) := by
    have ht' := cyclic (profile w)
    rwa [Gauge.size] at ht'
  funext i
  let j := i%w.length
  have hj := Nat.mod_lt i hw
  rw [←hb.mod_eq i,←hp.mod_eq i,profile_at w hj,←unboxed ht hd,
    exact_after hh hw ha.cycle hl (by omega) (by omega),ha]
  change atBit l (w.length+j)=atBit l j
  rw [Nat.add_comm]
  exact hp j

theorem observed (ht : Timed v.s U w) (hw : 0<w.length)
    (ha : Pattern v U l) (hl : 0<l.length) :
    atBit (project w)=atBit l := by
  obtain ⟨z,hz,he,hd⟩ := compass ht ha
  exact oriented hz hw hd he hl

theorem replay (h : Joint l (shrink w)) : atBit (project w)=atBit l := by
  obtain ⟨hl,hw,v,T,_,ha,ht⟩ := h
  exact observed (Audit.root_timed.mp ht) ((shrink_size w).mp hw.1) ha hl

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.oriented
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.observed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.replay
