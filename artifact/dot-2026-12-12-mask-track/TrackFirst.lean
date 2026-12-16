import TrackOrbit

/-!
# First return versus the original trajectory's exact physical root
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track

open RootWord Span

def First (x : Nat → Nat) (k : Nat) : Prop :=
  0<k ∧ x k=x 0 ∧ ∀ j, 0<j → x j=x 0 → k≤j

variable {s : State} {v : View} {x : Nat → Nat} {m : List Bool} {p a T U k : Nat}

theorem Path.at_launch (h : Path (hop p a) x) (ha : Aligned s (node p a (x 0)) U)
    (j : Nat) : x j=x 0 ↔ ∃ w, HighwayFrom s U (tick p j) w := by
  rw [h.period,highwayFrom_iff_reads]
  constructor
  · intro he n hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_assoc,ha,ha,he i]
  intro he i
  rw [←ha,←ha,←Nat.add_assoc,he _ (by omega)]

theorem Path.first_iff (h : Path (hop p a) x)
    (ha : Aligned s (node p a (x 0)) U) (k : Nat) :
    First x k ↔
      0<k ∧ (∃ w, HighwayFrom s U (tick p k) w) ∧
      ∀ j, 0<j → Travel s (tick p j) → k≤j := by
  constructor
  · rintro ⟨hk,he,hm⟩
    refine ⟨hk,(h.at_launch ha _).mp he,fun j hj hj' => hm j hj ?_⟩
    exact (h.travel hk he j).mpr ((ha.travel _).mp hj')
  rintro ⟨hk,he,hm⟩
  refine ⟨hk,(h.at_launch ha _).mpr he,fun j hj hj' => hm j hj ⟨U,?_⟩⟩
  exact (h.at_launch ha _).mp hj'

theorem Path.minimum (h : Path (hop p a) x)
    (ha : Aligned s (node p a (x 0)) U) (hs : ∀ R, Travel s R → 2*p∣R)
    (k : Nat) :
    First x k ↔ (∃ w, HighwayFrom s U (tick p k) w) ∧ Minimal s (tick p k) := by
  rw [h.first_iff ha]
  have hp := h.positive
  constructor
  · rintro ⟨hk,he,hm⟩
    refine ⟨he,Nat.mul_pos hp hk,⟨U,he⟩,fun R hR ht => ?_⟩
    obtain ⟨j,rfl⟩ := hs R ht
    have hj : 0<j := Nat.pos_of_mul_pos_left hR
    exact Nat.mul_le_mul_left _ (hm j hj ht)
  rintro ⟨he,hk,_,hm⟩
  refine ⟨Nat.pos_of_mul_pos_left hk,he,fun j hj ht => ?_⟩
  exact Nat.le_of_mul_le_mul_left (hm _ (Nat.mul_pos hp hj) ht) hp

theorem Path.marked (h : Path (hop (half m.length) a) x)
    (ha : Aligned v.s (node (half m.length) a (x 0)) U)
    (hm : Primitive m) (hv : Pattern v T m) (k : Nat) :
    First x k ↔ (∃ w, HighwayFrom v.s U (tick (half m.length) k) w) ∧
      Minimal v.s (tick (half m.length) k) :=
  h.minimum ha (fun _ ht => hm.aligned hv (echo_iff.mpr ht)) k

theorem actual_launch (hr : Rail (run v.s U) (half m.length) a)
    (hm : Primitive m) (hv : Pattern v T m) (k : Nat) :
    First (codes (half m.length) a (run v.s U)) k ↔
      (∃ w, HighwayFrom v.s U (tick (half m.length) k) w) ∧
      Minimal v.s (tick (half m.length) k) := by
  apply (follows hr).marked _ hm hv
  intro n
  rw [←read_at]
  exact (project hr).color n

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Path.at_launch
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Path.first_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Path.minimum
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Path.marked
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.actual_launch
