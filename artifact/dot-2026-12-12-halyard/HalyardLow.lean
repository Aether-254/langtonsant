import GaffProw
import ReeveChord

/-!
# The protected low approach

At a visit to (−2,−2) at index 28 the bit is still white.
The only two earlier contacts in range would be at 20 or 24;
the color at the western corner separates the cases at 24.
-/
namespace LangtonsAnt.Pigment.Halyard
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

open Gaff (Panel Quiet)

theorem white28 (a : Panel s) (p : (run s 28).pos=(-2,-2)) :
    (run s 28).board (-2,-2)=false := by
  refine (Spar.carry (k:=20) (by decide) p ?_).trans a.low
  intro i l m h
  have w := Mast.equal (h.trans p.symm)
  rcases (show i=20 ∨ i=24 by omega) with rfl|rfl
  · rw [a.frame.p.atP] at h;exact absurd h (by decide)
  cases x : (run s 20).board (-4,0) with
  | false =>
    rw [Reeve.far a.frame x] at h;exact absurd h (by decide)
  | true =>
    have b := (Spar.black a.frame x 24 (by decide) (by decide)).1
    rw [h] at b;exact absurd b (by decide)

theorem low30 (a : Panel s) : (run s 30).pos≠(-1,-1) := by
  have u : (run s 27).pos≠(-1,-2) := by
    intro h
    have b := (a.reach.guard.pass 27 (by decide) (by decide)).1
    rw [h] at b;exact absurd b (by decide)
  have v := Boom.blocked (i:=27) (x:=-2) (y:=-2) (Boom.even a.reach.chart (by decide))
      (a.reach.limit (by decide) (by decide)) u (white28 a)
  exact Boom.above (i:=29) (Boom.even a.reach.chart (by decide))
    (a.reach.limit (by decide) (by decide)) v

#print axioms white28
#print axioms low30
end LangtonsAnt.Pigment.Halyard
