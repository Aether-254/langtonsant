import TrackStep

/-!
# The graph's infinite paths are exactly codes of genuine rails
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track

open RootWord

variable {p a k j : Nat} {x : Nat → Nat}

theorem Path.route (h : Path (hop p a) x) :
    Route (fun i => node p a (x i)) p a := fun i => link (h i)

theorem Path.rail (h : Path (hop p a) x) (i : Nat) : Rail (node p a (x i)) p a :=
  h.route.rail i

theorem Path.valid (h : Path (hop p a) x) (i : Nat) : canonical p a (x i) :=
  (hop_iff.mp (h i)).1

theorem Path.index (h : Path (hop p a) x) (i : Nat) :
    codes p a (node p a (x 0)) i=x i := by
  have hc := (h.route.aligned i)
  apply Eq.trans _ (h.valid i)
  apply same_code
  intro n
  rw [read_at]
  exact hc n

theorem path_iff : Path (hop p a) x ↔ ∃ s, Rail s p a ∧ codes p a s=x := by
  constructor
  · exact fun h => ⟨_,h.rail 0,funext h.index⟩
  rintro ⟨s,h,rfl⟩
  exact follows h

theorem Path.pass (h : Path (hop p a) x) (hk : 0<k) (he : x k=x 0) :
    Pass (node p a (x 0)) p a k :=
  h.route.pass hk (congrArg (node p a) he)

theorem Path.period (h : Path (hop p a) x) (k : Nat) :
    x k=x 0 ↔ ReadPeriod (tick p k) (readColor (node p a (x 0))) := by
  constructor
  · intro he n
    rw [Nat.add_comm]
    have hh : Aligned (node p a (x 0)) (node p a (x k)) (tick p k) := h.route.aligned k
    rw [hh,he]
  intro hp
  apply Eq.trans (h.index k).symm
  apply Eq.trans _ (h.valid 0)
  apply same_code
  intro n
  rw [read_at,Nat.add_comm,hp n]

theorem Path.positive (h : Path (hop p a) x) : 0<2*p := (h.route 0).duration

theorem Path.travel (h : Path (hop p a) x) (hk : 0<k) (he : x k=x 0) (j : Nat) :
    x j=x 0 ↔ Travel (node p a (x 0)) (tick p j) := by
  rw [h.period,←echo_iff]
  exact ⟨fun hh => ⟨0,fun n _ => hh n⟩,
    fun hh => hh.now (Nat.mul_pos h.positive hk) ((h.period k).mp he)⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Path.route
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Path.rail
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Path.valid
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Path.index
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.path_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Path.pass
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Path.period
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Path.positive
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Path.travel
