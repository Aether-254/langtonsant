import TurnLabel

/-!
# Acceptance is invariant around a circuit and each edge advances the read phase by L
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns

open RootWord

variable {m w : List Bool} {z i k y : Nat} {x : Nat → Nat}

theorem motion (h : Path (advance m) x) (i : Nat) :
    Aligned (body m (x 0)) (body m (x i)) (tick (half m.length) i) :=
  (raw h).route.aligned i

theorem later {s t : State} {U E : Nat} (ha : Aligned s t U)
    (ht : Timed s E w) (hw : 0<w.length) : Timed t E (reroot w U) := by
  intro n
  rw [←ha,show U+(E+n)=E+U+n by omega]
  exact ht.move hw U n

theorem around (hm : Primitive m) (hx : Path (advance m) x)
    (hh : Accept m (x 0) k) (i : Nat) :
    Accept m (x i) k ∧
    label m (x i) k=reroot (label m (x 0) k) (tick (half m.length) i) := by
  let p := half m.length
  let w := label m (x 0) k
  let t := tick p i
  have ha := motion hx i
  have hj : Joint m w := joint hm hh
  have hd : m.length∣t := Nat.dvd_trans (half_dvd _) (Nat.dvd_mul_right _ _)
  have ht : Timed (body m (x 0)) (stampAt m k) w := (word_timed hh.pool hm).2
  refine identify hm (hj.advance hd) ((phase_size _ _).trans (label_size _ _ _))
    (advance_iff.mp (hx i)).1 ?_ (later ha ht hj.2.1.1)
  have hr : ReadPeriod (tick p k) (readColor (body m (x 0))) := (pool_least hh.pool hm).2.1
  intro n
  rw [←ha,←ha,←Nat.add_assoc]
  exact hr _

theorem carry (hm : Primitive m) (hh : Accept m z k)
    (he : walk (advance m) z i=some y) :
    Accept m y k ∧ label m y k=reroot (label m z k) (tick (half m.length) i) := by
  obtain ⟨x,hx,rfl,_⟩ := circuit_iff.mp hh.1
  rw [follows_walk hx] at he
  obtain rfl := Option.some.inj he
  exact around hm hx hh i

theorem edge (hm : Primitive m) (hh : Accept m z k) (he : advance m z=some y) :
    Accept m y k ∧ label m y k=reroot (label m z k) (2*half m.length) := by
  have h := carry hm hh (i:=1) he
  rwa [show tick (half m.length) 1=2*half m.length from Nat.mul_one _] at h

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.motion
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.later
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.around
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.carry
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.edge
