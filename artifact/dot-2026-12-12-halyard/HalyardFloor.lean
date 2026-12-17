import HalyardLow

/-!
# Two local lower obstructions

The black (−1,−2) forbids an early approach into (0,−2).
An alternative route through (1,−3) fails for the opposite color.
-/
namespace LangtonsAnt.Pigment.Halyard
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)


theorem dark28 (a : Panel s) : (run s 28).board (-1,-2)=true :=
  (a.reach.guard.pass.protect (by decide)).trans a.dark

theorem floor32 (a : Panel s) : (run s 32).pos≠(0,-2) := by
  intro h
  have e := Boom.horizontal (i:=31) h (Boom.even a.reach.chart (by decide))
    (a.reach.limit (by decide) (by decide))
  have b : (run s 31).board (-1,-2)=true :=
    (Spar.carry (k:=28) (by decide) (Spar.prior (i:=31) e)
      (by intro i l m;omega)).trans (dark28 a)
  exact low30 a (Spar.upper (i:=30) e b).1

theorem floor35 (a : Panel s) : (run s 35).pos≠(1,-2) := by
  have x : (run s 34).pos≠(1,-1) :=
    Boom.above (i:=33) (Boom.even a.reach.chart (by decide))
      (a.reach.limit (by decide) (by decide)) a.reach.down33
  apply Boom.blocked (i:=33) (x:=1) (y:=-3) (Boom.even a.reach.chart (by decide))
    (by rw [show (-3:Int)+2= -1 by decide];exact x) (a.reach.limit (by decide) (by decide))
  intro h
  refine (Spar.carry (k:=28) (by decide) h ?_).trans
    ((a.reach.guard.pass.protect (by decide)).trans a.down)
  intro i l m
  exact a.reach.limit l (.inl (by omega))

#print axioms dark28
#print axioms floor32
#print axioms floor35
end LangtonsAnt.Pigment.Halyard
