import GaffHook
import BoomRepeat

/-!
# A second blocked ascent at (−4,2)

At both 28 and 32 an arrival at this site would have to
head east. Two such approaches cannot occur four updates
apart unless the first came from an excluded cell.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem Panel.east32 (a : Panel s) (p : (run s 32).pos=(-4,2)) :
    Pin s 32 (-4,2) .east :=
  Boom.horizontal (i:=31) p (Boom.even a.reach.chart (by decide))
    (by rw [show (-4:Int)+1= -3 by decide];exact a.reach.up31)

theorem Panel.white32 (a : Panel s) (p : (run s 32).pos=(-4,2)) :
    (run s 32).board (-4,2)=false := by
  have b := (a.reach.guard.pass.protect (p:=(-4,2)) (by decide)).trans a.reach.chart.d
  refine (Spar.carry (k:=28) (by decide) p ?_).trans b
  intro j l m e
  rw [show j=28 by omega] at e
  have g := Boom.horizontal (i:=27) e (Boom.even a.reach.chart (by decide))
    (by rw [show (-4:Int)+1= -3 by decide];exact a.reach.west)
  apply Boom.noFour (i:=26) g b _ (a.east32 p)
  intro h
  have y := a.reach.low26
  rw [h] at y;exact absurd y (by decide)

theorem Panel.bar33 (a : Panel s) (c : Quiet s) : (run s 33).pos≠(-4,3) :=
  Boom.blocked (i:=31) (x:=-4) (y:=2) (Boom.even a.reach.chart (by decide))
    (a.left c) (by rw [show (-4:Int)+1= -3 by decide];exact a.reach.up31) a.white32

theorem Panel.east28 (a : Panel s) (p : (run s 28).pos=(-4,2)) :
    Pin s 28 (-4,2) .east :=
  Boom.horizontal (i:=27) p (Boom.even a.reach.chart (by decide))
    (by rw [show (-4:Int)+1= -3 by decide];exact a.reach.west)

theorem Panel.bar36 (a : Panel s) (r : (run s 20).board (-5,2)=false)
    (x : Pin s 36 (-4,2) .east) (b : (run s 36).board (-4,2)=true) :
    Pin s 28 (-4,2) .east := by
  by_cases h : (run s 32).pos=(-4,2)
  · exact False.elim (Boom.noFour (i:=30) (a.east32 h) (a.white32 h)
      (fun e => a.hook r e (a.east32 h)) x)
  by_cases m : (run s 28).pos=(-4,2)
  · exact a.east28 m
  have v : (run s 36).board (-4,2)=false := by
    refine (Spar.carry (k:=28) (by decide) x.atP ?_).trans
      ((a.reach.guard.pass.protect (by decide)).trans a.reach.chart.d)
    intro i l n e
    have w := Mast.equal (e.trans x.atP.symm)
    rcases (show i=28 ∨ i=32 by omega) with rfl|rfl
    · exact m e
    exact h e
  exact False.elim (Bool.noConfusion (v.symm.trans b))

#print axioms Panel.east32
#print axioms Panel.white32
#print axioms Panel.bar33
#print axioms Panel.east28
#print axioms Panel.bar36
end LangtonsAnt.Pigment.Gaff
