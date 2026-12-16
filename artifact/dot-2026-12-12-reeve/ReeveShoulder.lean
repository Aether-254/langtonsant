import ReeveChord
import ReeveReach

/-!
# Four blocked vertical and horizontal approaches

A descent at 29 bars the old upper-left at 30. The only
potential earlier read of (−2,0) at 32 sees white and cannot
lead north. Both flanks of the approach at 35 are then barred.
-/
namespace LangtonsAnt.Pigment.Reeve
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem Chord.low (a : Chord s) : (run s 30).pos≠(-3,1) := by
  intro h
  have v := Tern.climb (run s 29) 1
  rw [←run_add,show 29+1=30 by rfl,a.drop.atP,a.drop.face,show tax .south=0 by rfl,h] at v
  have m := Boom.bit (run s 30).dir
  simp only at v;omega

theorem Chord.west33 (a : Chord s) : (run s 33).pos≠(0,1) := by
  intro h
  have v := Wake.travel (run s 28) 5
  rw [←run_add,show 28+5=33 by rfl,a.west.atP,a.west.face,show tax .west=1 by rfl,h] at v
  have m := Boom.bit (run s 33).dir
  simp only at v;omega

theorem Chord.gate (a : Chord s) (e : Boom.Extent s) : (run s 33).pos≠(-2,1) := by
  apply Boom.blocked (i:=31) (x:=-2) (y:=0) (Boom.even e.chart (by decide)) (upper e) e.down31
  intro h
  refine (Spar.carry (k:=28) (by decide) h ?_).trans a.clear
  intro i l m;rw [show i=28 by omega,a.west.atP];decide

theorem Chord.shoulder (a : Chord s) (e : Boom.Extent s) : (run s 35).pos≠(-1,0) := by
  have v : (run s 34).pos≠(-1,1) :=
    Boom.above (i:=33) (Boom.even e.chart (by decide)) a.west33 (a.gate e)
  apply Boom.blocked (i:=33) (x:=-1) (y:=-1) (Boom.even e.chart (by decide))
    (by rw [show (-1:Int)+2=1 by decide];exact v) e.down33
  intro h
  refine (Spar.carry (k:=28) (by decide) h ?_).trans
    ((e.guard.pass.protect (by decide)).trans e.chart.b)
  intro j l m g
  have z := Wake.travel (run s 28) (j-28)
  rw [←run_add,show 28+(j-28)=j by omega,g,a.west.atP,a.west.face,
    show tax .west=1 by rfl] at z
  have c := Boom.bit (run s j).dir
  simp only at z;omega

#print axioms Chord.low
#print axioms Chord.west33
#print axioms Chord.gate
#print axioms Chord.shoulder
end LangtonsAnt.Pigment.Reeve
