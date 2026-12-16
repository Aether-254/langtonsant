import SpindleRank

/-!
# The mask-filtered graph has one bounded check per compressed vertex
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

open Punch.Bright

def body (m : List Bool) (z : Nat) :=
  node (half m.length) (fee m) (decode m z)

def successor (m : List Bool) (z : Nat) :=
  encode m (run (body m z) (2*half m.length))

def advance (m : List Bool) (z : Nat) : Option Nat :=
  let y := successor m z
  if encode m (body m z)==z &&
      hop (half m.length) (fee m) (decode m z)==some (decode m y)
  then some y else none

def names (m : List Bool) (x : Nat → Nat) (i : Nat) := decode m (x i)

variable {m : List Bool} {x : Nat → Nat} {y z : Nat}

theorem advance_iff :
    advance m z=some y ↔ encode m (body m z)=z ∧ successor m z=y ∧
      hop (half m.length) (fee m) (decode m z)=some (decode m y) := by
  unfold advance
  dsimp only
  split
  · next h =>
    rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
    rw [Option.some.injEq]
    exact ⟨fun he => ⟨h.1,he,he ▸ h.2⟩,fun he => he.2.1⟩
  next h =>
    rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
    constructor
    · intro he;contradiction
    rintro ⟨hh,rfl,hg⟩
    exact (h ⟨hh,hg⟩).elim

theorem closed (m : List Bool) : Closed (advance m) (card m) := by
  intro r z h
  obtain ⟨he,hz,_⟩ := advance_iff.mp h
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq he.symm) (encode_lt _ _),
    Nat.lt_of_le_of_lt (Nat.le_of_eq hz.symm) (encode_lt _ _)⟩

theorem rank (m : List Bool) :
    (¬∃ i k, 0<k ∧ walk (advance m) i k=some i) ↔
      Falls (advance m) (life (advance m) (card m)) ∧
      ∀ r, life (advance m) (card m) r<card m :=
  rank_iff (closed m) (Nat.pow_pos (by decide))

theorem raw (h : Path (advance m) x) : Path (hop (half m.length) (fee m)) (names m x) :=
  fun i => (advance_iff.mp (h i)).2.2

theorem same (h : Path (advance m) x) (i j : Nat) :
    names m x i=names m x j ↔ x i=x j := by
  constructor
  · intro he
    have ht : body m (x i)=body m (x j) := congrArg (node (half m.length) (fee m)) he
    exact (advance_iff.mp (h i)).1.symm.trans
      ((congrArg (encode m) ht).trans (advance_iff.mp (h j)).1)
  exact fun he => congrArg (decode m) he

theorem same_first (h : Path (advance m) x) (k : Nat) :
    First (names m x) k ↔ First x k := by
  simp only [First,same h]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.advance_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.closed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.rank
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.raw
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.same
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.same_first
