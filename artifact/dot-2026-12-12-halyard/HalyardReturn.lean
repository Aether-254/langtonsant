import HalyardPlain

/-!
# Black at index 38 forces an earlier crossing

The only compatible earlier read of the same site is at
index 34. No return from the white north predecessor to the
same east arrival is possible after four updates.
-/
namespace LangtonsAnt.Pigment.Halyard
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)


theorem second (a : Panel s) (p : Pin s 38 (-1,-1) .east)
    (c : (run s 38).board (-1,-1)=true) :
    Pin s 34 (-1,-1) .east ∧ (run s 34).board (-1,-1)=false := by
  have w : (run s 28).board (-1,-1)=false :=
    (a.reach.guard.pass.protect (by decide)).trans a.reach.chart.b
  have x : (run s 34).pos=(-1,-1) := by
    apply Classical.byContradiction
    intro h
    have g : (run s 38).board (-1,-1)=false := by
      refine (Spar.carry (k:=28) (by decide) p.atP ?_).trans w
      intro i l m b
      have k := Mast.equal (b.trans p.atP.symm)
      rcases (show i=30 ∨ i=34 by omega) with rfl|rfl
      · exact low30 a b
      exact h b
    exact Bool.noConfusion (g.symm.trans c)
  refine ⟨Boom.horizontal (i:=33) x (Boom.even a.reach.chart (by decide))
    (by rw [show (-1:Int)+1=0 by decide];exact a.reach.down33),
    (Spar.carry (k:=28) (by decide) x ?_).trans w⟩
  intro i l m b
  have k := Mast.equal (b.trans x.symm)
  rw [show i=30 by omega] at b
  exact low30 a b

theorem returned (p : Pin s 38 (-1,-1) .east) (u : Pin s 34 (-1,-1) .east)
    (w : (run s 34).board (-1,-1)=false) : (run s 32).pos=(-2,0) := by
  apply Classical.byContradiction
  intro h
  exact Boom.noFour (i:=32) u w (by rw [show (-1:Int)+1=0 by decide];exact h) p

#print axioms second
#print axioms returned
end LangtonsAnt.Pigment.Halyard
