import BeamReach

/-!
# A full physical block saturates both axes exactly at the drift mass
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Span

def lamp (v : View) := record v.s v.a v.b v.c v.d

def count (v : View) (t n : Nat) := (events v.s v.a v.b v.c v.d t n).length

def mileage (w : Point) := w.1.natAbs+w.2.natAbs

def ReadyPair (v : View) (t P : Nat) (w : Point) :=
  Reached v.s v.a v.b t P w.1 ∧ Reached v.yaw.s v.c v.d t P w.2

variable {v : View} {U t P q T : Nat} {w : Point}

theorem capacity (h : HighwayFrom v.s U P w) (ht : U≤t) :
    count v (t+P) P≤mileage w ∧
    (count v (t+P) P=mileage w ↔ ReadyPair v t P w) := by
  have he := growth h ht v.a v.b
  have hw : rise v.yaw.s v.c v.d (t+P) P≤w.2.natAbs ∧
      (rise v.yaw.s v.c v.d (t+P) P=w.2.natAbs ↔ Reached v.yaw.s v.c v.d t P w.2) :=
    growth (h.rotate .east) ht v.c v.d
  unfold count ReadyPair mileage
  rw [record_rises,←he.2,←hw.2]
  change _+rise v.yaw.s _ _ _ _≤_ ∧ (_+rise v.yaw.s _ _ _ _=_ ↔ _)
  omega

theorem observed_mass (h : HighwayFrom v.s U P w) (hq : 0<q) (ht : T≤t)
    (hc : SignalCycle v.s v.a v.b v.c v.d T q) :
    count v t P=mileage w := by
  obtain ⟨W,_,_,hh⟩ := event_schedule h v.a v.b v.c v.d
  have he := hh (t+q*W) (by have := Nat.le_mul_of_pos_left W hq;omega) 1
  rw [Nat.mul_one,Nat.one_mul,hc.events_shift ht] at he
  exact he

theorem cycle_of_ready (h : HighwayFrom v.s U P w) (hp : 0<P) (ht : U≤t)
    (hr : ReadyPair v t P w) : SignalCycle v.s v.a v.b v.c v.d (t+P) P := by
  intro n hn
  have he := axis_period h hp ht hr.1 n hn
  have hw := axis_period (h.rotate .east) hp ht hr.2 n hn
  rw [record,record,he,hw]

theorem cycle_iff_mass (h : HighwayFrom v.s U P w) (hp : 0<P) (ht : U≤t) :
    SignalCycle v.s v.a v.b v.c v.d (t+P) P ↔ count v (t+P) P=mileage w :=
  ⟨observed_mass h hp (Nat.le_refl _),fun hm =>
    cycle_of_ready h hp ht ((capacity h ht).2.mp hm)⟩

theorem cycle_iff_ready (h : HighwayFrom v.s U P w) (hp : 0<P) (ht : U≤t) :
    SignalCycle v.s v.a v.b v.c v.d (t+P) P ↔ ReadyPair v t P w :=
  (cycle_iff_mass h hp ht).trans (capacity h ht).2

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.capacity
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.observed_mass
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.cycle_of_ready
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.cycle_iff_mass
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.cycle_iff_ready
