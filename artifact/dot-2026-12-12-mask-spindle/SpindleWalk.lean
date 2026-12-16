import TrackFirst

/-!
# Finite walks and positive first returns of a partial function
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

def walk (f : Nat → Option Nat) (r : Nat) : Nat → Option Nat
  | 0 => some r
  | i+1 => (walk f r i).bind f

def Circuit (f : Nat → Option Nat) (r k : Nat) :=
  0<k ∧ walk f r k=some r ∧ ∀ j, 0<j → walk f r j=some r → k≤j

variable {f : Nat → Option Nat} {r z i j k : Nat} {x : Nat → Nat}

theorem split_walk (f : Nat → Option Nat) (r i j : Nat) :
    walk f r (i+j)=(walk f r i).bind (fun z => walk f z j) := by
  induction j with
  | zero => simp [walk]
  | succ j ih =>
    rw [←Nat.add_assoc,walk,ih,Option.bind_assoc];rfl

theorem before (h : walk f r j=some z) (hi : i≤j) : ∃ u, walk f r i=some u := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [split_walk] at h
  cases he : walk f r i with
  | none => rw [he] at h;contradiction
  | some u => exact ⟨u,rfl⟩

theorem repeat_walk (h : walk f r k=some r) (t : Nat) : walk f r (k*t)=some r := by
  induction t with
  | zero => rw [Nat.mul_zero];rfl
  | succ t ih => rw [Nat.mul_succ,split_walk,ih];exact h

theorem follows_walk (h : Path f x) (n : Nat) : walk f (x 0) n=some (x n) := by
  induction n with
  | zero => rfl
  | succ i ih => rw [walk,ih];exact h i

theorem of_loop (hk : 0<k) (h : walk f r k=some r) : ∃ x, Path f x ∧ x 0=r := by
  have hh (i : Nat) : ∃ z, walk f r i=some z :=
    before (repeat_walk h i) (Nat.le_mul_of_pos_left _ hk)
  let x := fun i => (hh i).choose
  have hx (i : Nat) : walk f r i=some (x i) := (hh i).choose_spec
  refine ⟨x,fun i => ?_,Option.some.inj (hx 0).symm⟩
  have he := hx (i+1)
  rwa [walk,hx,Option.bind_some] at he

theorem first_iff (h : Path f x) (k : Nat) :
    Circuit f (x 0) k ↔ First x k := by
  simp only [Circuit,First,follows_walk h,Option.some.injEq]

theorem circuit_iff :
    Circuit f r k ↔ ∃ x, Path f x ∧ x 0=r ∧ First x k := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := of_loop h.1 h.2.1
    exact ⟨x,hx,rfl,(first_iff hx k).mp h⟩
  rintro ⟨x,hx,rfl,h⟩
  exact (first_iff hx k).mpr h

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.split_walk
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.before
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.repeat_walk
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.follows_walk
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.of_loop
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.first_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.circuit_iff
