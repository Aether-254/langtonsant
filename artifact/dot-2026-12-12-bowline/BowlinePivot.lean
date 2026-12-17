import BowlineTall
import GaffPrior34
import ReeveReach

/-!
# Uniqueness of the closing perch at index 42

The same-site mod-four clock puts the last eligible credit
at 34. Even without knowing when the actual credit occurred,
its site must be the point (−1,1).
-/
namespace LangtonsAnt.Pigment.Bowline
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)

theorem only (a : Panel s) (l : (run s 20).board (-6,4)=false)
    (c : Quiet s) (h : Spar.Anchor s 42) : Pin s 42 (-1,1) .east := by
  refine ⟨?_,h.face⟩
  have b := h.residue
  obtain ⟨i,u,y⟩ := h.hit
  have z := Mast.equal y
  have g := h.level
  by_cases m : i<31
  · have x := Reeve.trace a.reach i m (y.symm ▸ g)
    rw [y] at x
    rcases x with p|p|p
    · rw [p] at b;simp only at b;omega
    · exact p
    rw [p] at b;simp only at b;omega
  rw [show i=34 by omega] at y
  have x := a.reach.arc.east 34 (by decide)
  have v := a.height (i:=34) (by decide)
  rw [y] at x v
  unfold weight at g
  have f : (run s 34).pos≠(1,-1) :=
    Boom.above (i:=33) (Boom.even a.reach.chart (by decide))
      (a.reach.limit (by decide) (by decide)) a.reach.down33
  have k : (run s 42).pos.1≠1 :=
    fun _ => f (by rw [y];apply Prod.ext <;> simp only <;> omega)
  have n : (run s 42).pos.1≠ -3 :=
    fun _ => a.over34 c (by rw [y];apply Prod.ext <;> simp only <;> omega)
  have d : (run s 42).pos.1≠ -5 :=
    fun _ => tall a l c (by rw [y];apply Prod.ext <;> simp only <;> omega)
  apply Prod.ext <;> simp only <;> omega

#print axioms only
end LangtonsAnt.Pigment.Bowline
