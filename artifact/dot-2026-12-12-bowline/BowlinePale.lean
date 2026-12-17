import BowlineWall
import BowlineLatch

/-!
# No white-corner return at index 40

The lower central cell is white after the original loop.
If consumed at 36, the prescribed east arrival cannot be
repeated four updates later; if not, the required color fails.
-/
namespace LangtonsAnt.Pigment.Bowline
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)

theorem pale (a : Panel s) (x : (run s 20).board (-4,0)=false)
    (z : Latch s) : False := by
  obtain ⟨w,y⟩ := white a.frame x
  have h := wall31 a w y
  have g := wall32 a h
  have r : (run s 34).pos≠(-3,1) :=
    Boom.above (i:=33) (Boom.even a.reach.chart (by decide))
      (by rw [show (-3:Int)+1= -2 by decide];exact w.gate a.reach) (wall33 a w h)
  by_cases p : (run s 36).pos=(-2,0)
  · have u : (run s 36).board (-2,0)=false := by
      refine (Spar.carry (k:=28) (by decide) p ?_).trans w.clear
      intro i l m q
      have b := Mast.equal (q.trans p.symm)
      rcases (show i=28 ∨ i=32 by omega) with rfl|rfl
      · rw [w.west.atP] at q;exact absurd q (by decide)
      exact g q
    have f := Boom.horizontal (i:=35) p (Boom.even a.reach.chart (by decide))
      (by rw [show (-2:Int)+1= -1 by decide];exact w.shoulder a.reach)
    exact Boom.noFour (i:=34) f u r z.low
  have d : (run s 40).board (-2,0)=false := by
    refine (Spar.carry (k:=28) (by decide) z.low.atP ?_).trans w.clear
    intro i l m q
    have b := Mast.equal (q.trans z.low.atP.symm)
    rcases (show i=28 ∨ i=32 ∨ i=36 by omega) with rfl|rfl|rfl
    · rw [w.west.atP] at q;exact absurd q (by decide)
    · exact g q
    exact p q
  exact Bool.noConfusion (d.symm.trans z.dark)

#print axioms pale
end LangtonsAnt.Pigment.Bowline
