import TriPhysical
import DuetFrame

namespace LangtonsAnt.ExposedColumn.Trio.Certified
open Duet.Certified

/-- The three-column cap applies to any of the four oriented versions
of the supported diagonal band, with aligned arrivals in that frame. -/
theorem capacity12_frame (r : Direction) {X B : Int} {s : State} {n : Nat}
    (hx : col r s < X-12)
    (hw : ∀ p : Point, X-12 ≤ (rotatePoint r p).1 → s.board p=false)
    (ha : (B+1)%2=axisParity (rotateState r s))
    (hs : ∀ i, i≤n →
      B ≤ weight (rotatePoint r (run s i).pos) ∧ weight (rotatePoint r (run s i).pos) ≤ B+14)
    (he : ∀ i, i≤n → col r (run s i) ≤ X) :
    frameReturns r X s n ≤ 12 := by
  rw [frameReturns_eq]
  refine capacity12 (N:=n) hx ?_ ha ?_ ?_
  · intro p hp
    exact hw (rotatePoint (inverseRotation r) p) (by simpa using hp)
  · intro i hi
    rw [rotate_run]
    exact hs i hi
  · intro i hi
    rw [rotate_run]
    exact he i hi

#print axioms capacity12_frame
end LangtonsAnt.ExposedColumn.Trio.Certified
