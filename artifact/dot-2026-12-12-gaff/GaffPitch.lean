import GaffDark

/-!
# The forced west entry after the black corner

The upper contact descends to an unvisited white. The
one possible timely mark at index 25 is blocked.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem Panel.bar25 (a : Panel s) (d : (run s 20).board (-4,0)=true) :
    (run s 25).pos≠(-4,1) := by
  refine Boom.blocked (i:=23) (x:=-4) (y:=0) (Boom.even a.reach.chart (by decide))
    ?_ (by rw [show (-4:Int)+1= -3 by decide];exact Boom.duck a.frame d) ?_
  · intro h
    have y := a.height (i:=24) (by decide)
    rw [h] at y;exact absurd y (by decide)
  intro h
  exact (Spar.carry (k:=21) (by decide) h (by intro i l m;omega)).trans (a.frame.p.toggle d)

theorem Panel.return30 (a : Panel s) (x : Pin s 28 (-4,2) .east) :
    Pin s 30 (-5,1) .west := by
  have d := a.dark20 x
  have p : Pin s 21 (-4,-1) .south := a.frame.p.next d
  have j : (run s 28).board (-4,2)=false :=
    (a.reach.guard.pass.protect (by decide)).trans a.reach.chart.d
  have h : Pin s 29 (-4,1) .south := x.next j
  have w : (run s 29).board (-4,1)=false := by
    refine (Spar.carry (k:=20) (by decide) h.atP ?_).trans a.frame.up
    intro i b l k
    have m := Mast.equal (k.trans h.atP.symm)
    rcases (show i=21 ∨ i=25 by omega) with rfl|rfl
    · rw [p.atP] at k;exact absurd k (by decide)
    exact a.bar25 d k
  exact h.next w

#print axioms Panel.bar25
#print axioms Panel.return30
end LangtonsAnt.Pigment.Gaff
