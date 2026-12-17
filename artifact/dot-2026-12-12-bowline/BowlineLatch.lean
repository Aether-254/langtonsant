import ReeveLift
import BowlineLedge
import HalyardTurn

/-!
# The last inward approach

The penultimate central cell must be entered from the west,
not from the east: an eastern approach would have needed one
of two incompatible prior reads.
-/
namespace LangtonsAnt.Pigment.Bowline
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)

structure Latch (s : State) : Prop where
  high : Pin s 42 (-1,1) .east
  pass : (run s 41).board (-2,1)=false
  low : Pin s 40 (-2,0) .east
  dark : (run s 40).board (-2,0)=true

theorem bar39 (a : Panel s) (c : Quiet s) (p : (run s 41).pos=(-2,1))
    (w : (run s 41).board (-2,1)=false) : (run s 39).pos≠(-1,0) := by
  apply Boom.blocked (i:=37) (x:=-1) (y:=-1) (Boom.even a.reach.chart (by decide))
    (by rw [show (-1:Int)+2=1 by decide];exact upper38 a c p w)
    (by rw [show (-1:Int)+1=0 by decide];exact Halyard.plain37 a c)
  intro h
  have e := Boom.horizontal (i:=37) h (Boom.even a.reach.chart (by decide))
    (by rw [show (-1:Int)+1=0 by decide];exact Halyard.plain37 a c)
  exact Bool.eq_false_iff.mpr fun b => Halyard.noTurn a e b

theorem latch (a : Panel s) (c : Quiet s) (x : Pin s 42 (-1,1) .east)
    (w : (run s 41).board (-2,1)=false) : Latch s := by
  have p : (run s 41).pos=(-2,1) := Spar.prior (i:=41) x
  have u : (run s 40).pos≠(-2,2) := by
    rw [(Spar.lower (i:=40) x w).1];decide
  have d := Reeve.lift (i:=39) (x:=-2) (y:=0) (Boom.even a.reach.chart (by decide))
    u (by rw [show (-2:Int)+1= -1 by decide];exact bar39 a c p w) p
  exact ⟨x,w,d.2.1,d.2.2⟩

#print axioms bar39
#print axioms latch
end LangtonsAnt.Pigment.Bowline
