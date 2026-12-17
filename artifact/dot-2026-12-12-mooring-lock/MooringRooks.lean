import MooringLocked

/-!
# Both locks force a nonattacking placement of the active marks

The two axis credits are separate but derive from a
single list of initial black contacts. Satisfying both
locks at the same cap therefore precludes sharing any
row or column among those contacts.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

variable {c t : Nat} {u z : Point}

def VerticalLock (s : State) (k t N c : Nat) :=
  Lock s.pos.2 (run s k).pos.2 (run s t).pos.2 (run s N).pos.2 N c

theorem other_lock (w : VerticalLock s k t N c) :
    WindowLock (turnSide s) k t N c := by
  unfold WindowLock x turnSide
  rw [rotate_run,rotate_run,rotate_run]
  exact w

theorem side_le (v : (active s N).length≤c) : (active (turnSide s) N).length≤c := by
  have h := (simple (rotateState .east s) N).1.length_le_of_subset (transported _ _ _)
  rw [List.length_map] at h
  exact Nat.le_trans h v

theorem vertical_interior (a : k≤N) (b : t≤N) (v : (active s N).length≤c)
    (w : VerticalLock s k t N c) (h : u∈active s N) :
    (s.pos.2<u.2 ∧ u.2<(run s k).pos.2) ∨
    ((run s t).pos.2<u.2 ∧ u.2<s.pos.2) := by
  have g := interior a b (side_le v) (other_lock w) (enters (r:=.east) h)
  unfold Inner x turnSide at g
  rw [rotate_run,rotate_run] at g
  exact g

theorem distinct_y (a : k≤N) (b : t≤N) (v : (active s N).length≤c)
    (w : VerticalLock s k t N c) (hu : u∈active s N) (hz : z∈active s N)
    (e : u.2=z.2) : u=z := by
  have h := distinct_x a b (side_le v) (other_lock w)
    (enters (r:=.east) hu) (enters (r:=.east) hz) e
  have g := congrArg (rotatePoint .west) h
  simpa only [show Direction.west=inverseRotation .east from rfl,rotatePoint_inverse] using g

theorem rooks (p : i≤N) (q : j≤N) (a : k≤N) (b : t≤N)
    (v : (active s N).length≤c) (w : WindowLock s i j N c) (y : VerticalLock s k t N c) :
    (active s N).length=c ∧
      ∀ u∈active s N, ∀ z∈active s N, u≠z → u.1≠z.1 ∧ u.2≠z.2 :=
  ⟨(lock_eq p q v w).2.2.2,fun _ hu _ hz g =>
    ⟨fun e => g (distinct_x p q v w hu hz e),fun e => g (distinct_y a b v y hu hz e)⟩⟩

#print axioms other_lock
#print axioms side_le
#print axioms vertical_interior
#print axioms distinct_y
#print axioms rooks
end LangtonsAnt.Foreland.Mooring
