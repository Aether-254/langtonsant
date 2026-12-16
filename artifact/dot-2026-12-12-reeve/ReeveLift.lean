import BoomBack
import BoomArc

/-!
# A forced lower approach to a vertical visit

The east-facing predecessor, not just its position, is forced by
the exclusion to its right. Thus a northern departure consumes
a black site and immediately leaves it white.
-/
namespace LangtonsAnt.Pigment.Reeve
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem lift (e : tax (run s (i+1)).dir=1)
    (above : (run s (i+1)).pos≠(x,y+2))
    (right : (run s i).pos≠(x+1,y))
    (h : (run s (i+2)).pos=(x,y+1)) :
    Pin s (i+2) (x,y+1) .north ∧ Pin s (i+1) (x,y) .east ∧
      (run s (i+1)).board (x,y)=true := by
  have move₂ := move_into s (i+1)
  rw [h] at move₂
  have d : ∀ a b, tax a=1 → turn b a=.north ∨ turn b a=.south := by
    intro a b;cases a <;> cases b <;> decide
  have n := d _ (readColor s (i+1)) e
  rw [turn_into] at n
  rcases n with m|m <;> rw [m] at move₂ <;> simp only [move,Prod.mk.injEq] at move₂
  · have p : (run s (i+1)).pos=(x,y) := by apply Prod.ext <;> simp only <;> omega
    have a := Boom.horizontal p e right
    refine ⟨⟨h,m⟩,a,?_⟩
    cases w : (run s (i+1)).board (x,y) with
    | true => rfl
    | false =>
      have b : Pin s (i+2) (x,y-1) .south := a.next w
      exact False.elim (absurd (m.symm.trans b.face) (by decide))
  exact False.elim (above (by apply Prod.ext <;> simp only <;> omega))


#print axioms lift
end LangtonsAnt.Pigment.Reeve
