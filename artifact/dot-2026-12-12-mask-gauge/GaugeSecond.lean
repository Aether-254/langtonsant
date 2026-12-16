import GaugeReads

/-!
# The second lap determines the literal record phase, in every orientation
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

open Span RootWord

variable {v : View} {w l : List Bool} {U : Nat}

theorem east (ht : Timed v.s U w) (hw : Primitive w)
    (hd : (run v.s U).dir=.east) (ha : Pattern v U l) (hl : 0<l.length) :
    atBit (profile w)=atBit l := by
  have hh := moves ht hw
  obtain ⟨W,_,he,_⟩ := event_schedule hh v.a v.b v.c v.d
  have hp : ReadPeriod w.length (atBit l) := word_of_late ha hl (U:=W) he
  have ht' : ReadPeriod w.length (atBit (profile w)) := by
    have := cyclic (profile w)
    rwa [size] at this
  funext i
  let j := i%w.length
  have hj := Nat.mod_lt i hw.1
  rw [←ht'.mod_eq i,←hp.mod_eq i,profile_at w hj,←unboxed ht hd,
    exact_after hh hw.1 ha.cycle hl (by omega) (by omega)]
  rw [ha]
  change atBit l (w.length+j)=atBit l j
  rw [Nat.add_comm]
  exact hp j

theorem compass (ht : Timed v.s U w) (ha : Pattern v U l) :
    ∃ z : View, Timed z.s U w ∧ Pattern z U l ∧ (run z.s U).dir=.east := by
  have hs (z : View) : (run z.yaw.s U).dir=(run z.s U).dir.right := by
    unfold View.yaw;dsimp only;rw [rotate_run];rfl
  have turn (z : View) (h : Timed z.s U w) : Timed z.yaw.s U w := h.rotate .east
  cases hd : (run v.s U).dir with
  | east => exact ⟨v,ht,ha,hd⟩
  | north => exact ⟨v.yaw,turn v ht,ha.yaw,by rw [hs,hd];rfl⟩
  | west => exact ⟨v.yaw.yaw,turn _ (turn v ht),ha.yaw.yaw,by rw [hs,hs,hd];rfl⟩
  | south => exact ⟨v.yaw.yaw.yaw,turn _ (turn _ (turn v ht)),ha.yaw.yaw.yaw,
      by rw [hs,hs,hs,hd];rfl⟩

/-- The observation may use any historical box. No legitimacy premise is
    needed here, just the actual simultaneous periodic observations. -/
theorem decode (ht : Timed v.s U w) (hw : Primitive w)
    (ha : Pattern v U l) (hl : 0<l.length) : atBit (profile w)=atBit l := by
  obtain ⟨z,hz,he,hd⟩ := compass ht ha
  exact east hz hw hd he hl

theorem exact_profile (h : Joint l w) : atBit (profile w)=atBit l := by
  obtain ⟨hl,hw,v,U,_,ha,ht⟩ := h
  exact decode ht hw ha hl

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.east
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.compass
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.decode
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.exact_profile
