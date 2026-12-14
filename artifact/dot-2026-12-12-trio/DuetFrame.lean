import DuetPhysical
import Symmetry

namespace LangtonsAnt.ExposedColumn.Duet.Certified
open Lift

def col (r : Direction) (s : State) : Int := (rotatePoint r s.pos).1

def frameReturns (r : Direction) (X : Int) (s : State) : Nat → Nat
  | 0 => 0
  | n+1 =>
      (if col r s=X ∧ col r (step s)<X then 1 else 0) +
        frameReturns r X (step s) n

theorem frameReturns_eq (r : Direction) (X : Int) (s : State) (n : Nat) :
    frameReturns r X s n = returns X (rotateState r s) n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [frameReturns,returns,rotate_step,ih]
    rfl

/-- The cap works for any quarter-turn frame. Its freshness and strip
conditions are phrased on the original board and orbit. -/
theorem capacity17_frame (r : Direction) {X B : Int} {s : State} {n : Nat}
    (hx : col r s < X-5)
    (hw : ∀ p : Point, X-5 ≤ (rotatePoint r p).1 → s.board p=false)
    (ha : (B+1)%2=axisParity (rotateState r s))
    (hs : ∀ i, i≤n →
      B ≤ weight (rotatePoint r (run s i).pos) ∧ weight (rotatePoint r (run s i).pos) ≤ B+14)
    (he : ∀ i, i≤n → col r (run s i) ≤ X) :
    frameReturns r X s n ≤ 17 := by
  rw [frameReturns_eq]
  refine capacity17 (N:=n) hx ?_ ha ?_ ?_
  · intro p hp
    exact hw (rotatePoint (inverseRotation r) p) (by simpa using hp)
  · intro i hi
    rw [rotate_run]
    exact hs i hi
  · intro i hi
    rw [rotate_run]
    exact he i hi

#print axioms frameReturns_eq
#print axioms capacity17_frame
end LangtonsAnt.ExposedColumn.Duet.Certified
