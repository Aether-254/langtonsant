import GaffProw
import ReeveReach

/-!
# Only two even perches can supply a pivot at index 40

The horizontal residue leaves three candidates at the last
possible credit time. The exposed upper approach rules out
the outermost of those three.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem perch (a : Panel s) (c : Quiet s) (h : Spar.Anchor s 40) :
    Pin s 40 (0,0) .east ∨ Pin s 40 (-2,2) .east := by
  have b := h.residue
  obtain ⟨i,u,y⟩ := h.hit
  have z := Mast.equal y
  have g := h.level
  by_cases m : i<31
  · have x := Reeve.trace a.reach i m (y.symm ▸ g)
    rw [y] at x
    rcases x with p|p|p
    · exact .inl ⟨p,h.face⟩
    · rw [p] at b;simp only at b;omega
    exact .inr ⟨p,h.face⟩
  rw [show i=32 by omega] at y
  have x := a.reach.arc.east 32 (by decide)
  have v := a.height (i:=32) (by decide)
  rw [y] at x v
  unfold weight at g
  by_cases e : (run s 40).pos.1=0
  · exact .inl ⟨by apply Prod.ext <;> simp only <;> omega,h.face⟩
  by_cases f : (run s 40).pos.1= -2
  · exact .inr ⟨by apply Prod.ext <;> simp only <;> omega,h.face⟩
  exact False.elim (a.left c (by rw [y];apply Prod.ext <;> simp only <;> omega))

#print axioms perch
end LangtonsAnt.Pigment.Gaff
