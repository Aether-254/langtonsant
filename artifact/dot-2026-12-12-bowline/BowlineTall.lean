import GaffProw
import GaffShore

/-!
# A barrier to a credit at (−5,5)

The turn at (−6,4) would have to see a black site, but any
earlier matching contact lies too high. The pre-read color
there is supplied by GAFF’s outer shore, not a new premise
on a physical record.
-/
namespace LangtonsAnt.Pigment.Bowline
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)

theorem sail (a : Panel s) (l : (run s 20).board (-6,4)=false)
    (h : (run s 32).pos=(-6,4)) : (run s 32).board (-6,4)=false := by
  refine (Spar.carry (k:=20) (by decide) h ?_).trans l
  intro i m n y
  by_cases w : 23≤i
  · have b := a.height w
    rw [y] at b;simp only at b;omega
  have x := Mast.equal (y.trans h.symm)
  rw [show i=20 by omega,a.frame.p.atP] at y;exact absurd y (by decide)

theorem tall (a : Panel s) (l : (run s 20).board (-6,4)=false)
    (c : Quiet s) : (run s 34).pos≠(-5,5) := by
  have u : (run s 32).pos≠(-6,6) := by
    intro h
    have v := a.height (i:=32) (by decide)
    rw [h] at v;exact absurd v (by decide)
  have p := Boom.blocked (i:=31) (x:=-6) (y:=4) (Boom.even a.reach.chart (by decide))
    u (by rw [show (-6:Int)+1= -5 by decide];exact a.tip) (sail a l)
  refine Boom.above (i:=33) (Boom.even a.reach.chart (by decide)) ?_ p
  intro h
  have v := c 33 (by decide)
  rw [h] at v;exact absurd v (by decide)

#print axioms sail
#print axioms tall
end LangtonsAnt.Pigment.Bowline
