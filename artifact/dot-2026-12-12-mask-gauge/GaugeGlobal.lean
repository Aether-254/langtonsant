import GaugeSecond

/-!
# Eventual exact decoding on any observed board, with the original time origin
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

open Span RootWord

variable {s : State} {v : View} {w : List Bool} {U P : Nat}

theorem observe (h : SignalCycle v.s v.a v.b v.c v.d U P) (hp : 0<P) :
    ∃ l : List Bool, 0<l.length ∧ Pattern v U l := by
  let l := (List.range P).map (fun i => lamp v (U+i))
  have hs : l.length=P := by simp [l]
  have hl : 0<l.length := by omega
  refine ⟨l,hl,(pattern_iff hl).mpr ⟨by rwa [hs],fun i hi => ?_⟩⟩
  simp [l,List.getElem?_range (by omega : i<P)]

/-- Only whole read periods are skipped: phase zero is preserved. -/
theorem scheduled (ht : Timed v.s U w) (hw : Primitive w) :
    ∃ j, Timed v.s (U+w.length*j) w ∧ Pattern v (U+w.length*j) (profile w) := by
  obtain ⟨j,_,he,_⟩ := event_schedule (moves ht hw) v.a v.b v.c v.d
  have hh := Nat.le_mul_of_pos_left j hw.1
  have hs : SignalCycle v.s v.a v.b v.c v.d (U+w.length*j) w.length :=
    fun n hn => he n (by omega)
  obtain ⟨l,hl,ha⟩ := observe hs hw.1
  have hr : Timed v.s (U+w.length*j) w := by
    intro i
    rw [Nat.add_right_comm,Nat.add_assoc,ht]
    exact (cyclic w).mul j i
  refine ⟨j,hr,fun i => ?_⟩
  exact (ha i).trans (congrFun (decode hr hw ha hl).symm i)

/-- No finite-ink assumption, and no claim that the first two blocks
    of the actual observation already equal the decoder. -/
theorem eventual (ht : Timed v.s U w) (hw : Primitive w) :
    ∃ N, ∀ i≥N, lamp v (U+i)=atBit (profile w) i := by
  obtain ⟨j,_,ha⟩ := scheduled ht hw
  refine ⟨w.length*j,fun i hi => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [←Nat.add_assoc,ha]
  have hc := (cyclic (profile w)).mul j n
  rw [size,Nat.add_comm n] at hc
  exact hc.symm

theorem eventual_late (hw : Primitive w)
    (ht : ∃ A, ∀ i≥A, readColor v.s (U+i)=atBit w i) :
    ∃ N, ∀ i≥N, lamp v (U+i)=atBit (profile w) i := by
  obtain ⟨A,hA⟩ := ht
  have hh := Nat.le_mul_of_pos_left A hw.1
  have hr : Timed v.s (U+w.length*A) w := by
    intro i
    rw [Nat.add_right_comm,Nat.add_assoc,hA _ (by omega)]
    exact (cyclic w).mul A i
  obtain ⟨N,hN⟩ := eventual (v:=v) hr hw
  refine ⟨w.length*A+N,fun i hi => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (by omega : w.length*A≤i)
  rw [←Nat.add_assoc,hN _ (by omega)]
  have hc := (cyclic (profile w)).mul A n
  rw [size,Nat.add_comm n] at hc
  exact hc.symm

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.observe
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.scheduled
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.eventual
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.eventual_late
