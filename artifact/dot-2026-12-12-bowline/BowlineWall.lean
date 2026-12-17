import BowlineWhite

/-!
# The white branch blocks two horizontal entries

At 31 and 33 the short approach would have to turn
north on white. Ruling out these approaches closes the
two paths back into the center.
-/
namespace LangtonsAnt.Pigment.Bowline
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)

theorem wall31 (a : Panel s) (w : Reeve.Chord s)
    (y : (run s 30).pos=(-3,-1) → (run s 30).board (-3,-1)=false) :
    (run s 31).pos≠(-3,0) := by
  apply Boom.blocked (i:=29) (x:=-3) (y:=-1) (Boom.even a.reach.chart (by decide))
    (by rw [show (-1:Int)+2=1 by decide];exact w.low) _ y
  rw [w.drop.atP];decide

theorem wall32 (a : Panel s) (e : (run s 31).pos≠(-3,0)) :
    (run s 32).pos≠(-2,0) :=
  Boom.above (i:=31) (Boom.even a.reach.chart (by decide))
    (by rw [show (-2:Int)+1= -1 by decide];exact a.reach.down31) e

theorem wall33 (a : Panel s) (w : Reeve.Chord s) (e : (run s 31).pos≠(-3,0)) :
    (run s 33).pos≠(-4,1) := by
  refine Boom.blocked (i:=31) (x:=-4) (y:=0) (Boom.even a.reach.chart (by decide))
    ?_ (by rw [show (-4:Int)+1= -3 by decide];exact e) ?_
  · intro h
    have v := Tern.climb (run s 29) 3
    rw [←run_add,show 29+3=32 by rfl,w.drop.atP,w.drop.face,show tax .south=0 by rfl,h] at v
    have u := Boom.bit (run s 32).dir
    simp only at v;omega
  intro h
  have b : (run s 28).board (-4,0)=true := by
    cases u : (run s 28).board (-4,0) with
    | true => rfl
    | false =>
      have z : Pin s 29 (-4,1) .north := w.west.next u
      exact absurd (z.face.symm.trans w.drop.face) (by decide)
  exact (Spar.carry (k:=29) (by decide) h (by intro i l m;omega)).trans (w.west.toggle b)

#print axioms wall31
#print axioms wall32
#print axioms wall33
end LangtonsAnt.Pigment.Bowline
