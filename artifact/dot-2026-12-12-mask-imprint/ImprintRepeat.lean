import AuditWitness

/-!
# Geometric reading of a repeated block without extracting the primitive read root
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint

open Span RootWord

variable {v : View} {w l : List Bool} {U : Nat}

/-- Extend the second-lap formula to any positive spelling. -/
theorem east (ht : Timed v.s U w) (hw : 0<w.length)
    (hd : (run v.s U).dir=.east) (ha : Pattern v U l) (hl : 0<l.length) :
    atBit (Gauge.profile w)=atBit l := by
  obtain ⟨_,hh⟩ := Audit.motion hw ht
  obtain ⟨W,_,he,_⟩ := event_schedule hh v.a v.b v.c v.d
  have hp : ReadPeriod w.length (atBit l) := word_of_late ha hl (U:=W) he
  have ht' : ReadPeriod w.length (atBit (Gauge.profile w)) := by
    have := cyclic (Gauge.profile w)
    rwa [Gauge.size] at this
  funext i
  have hj := Nat.mod_lt i hw
  rw [←ht'.mod_eq i,←hp.mod_eq i,Gauge.profile_at w hj,←Gauge.unboxed ht hd,
    Gauge.exact_after hh hw ha.cycle hl (by omega) (by omega),ha]
  change atBit l (w.length+i%w.length)=atBit l (i%w.length)
  rw [Nat.add_comm]
  exact hp _

theorem decode (ht : Timed v.s U w) (hw : 0<w.length)
    (ha : Pattern v U l) (hl : 0<l.length) : atBit (Gauge.profile w)=atBit l := by
  obtain ⟨z,hz,he,hd⟩ := Gauge.compass ht ha
  exact east hz hw hd he hl

theorem repeat_profile (h : Audit.Written w) :
    atBit (Gauge.profile w)=atBit (Gauge.profile (shrink w)) := by
  obtain ⟨hp,s,hs,U,ht⟩ := h
  obtain ⟨v,rfl,_⟩ := Gauge.enclosed hs
  obtain ⟨_,hh⟩ := Audit.motion hp ht
  obtain ⟨j,_,he,_⟩ := event_schedule hh v.a v.b v.c v.d
  have hm := Nat.le_mul_of_pos_left j hp
  have ha : SignalCycle v.s v.a v.b v.c v.d (U+w.length*j) w.length :=
    fun n hn => he n (by omega)
  obtain ⟨l,hl,hv⟩ := Gauge.observe ha hp
  have hr : Timed v.s (U+w.length*j) w := by
    intro i
    rw [Nat.add_right_comm,Nat.add_assoc,ht]
    exact (cyclic w).mul j i
  rw [decode hr hp hv hl,Gauge.decode (Audit.root_timed.mpr hr) (shrink_primitive hp) hv hl]

theorem repeat_extract (h : Audit.Written w) :
    Gauge.extract w=Gauge.extract (shrink w) :=
  (Gauge.equal (by rw [Gauge.size];exact h.1)
    (by rw [Gauge.size];exact (shrink_size _).mpr h.1)).mpr (repeat_profile h)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.east
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.decode
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.repeat_profile
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint.repeat_extract
