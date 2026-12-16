import BoomBack

/-!
# A two-step obstruction to a specified vertical arrival

An upper approach needs its actual upper predecessor. The
lower alternative needs either a westward approach into the
previous cell or a black read there. These three tests suffice.
-/
namespace LangtonsAnt.Pigment.Boom
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem blocked (e : tax (run s (i+1)).dir=1)
    (above : (run s (i+1)).pos≠(x,y+2))
    (right : (run s i).pos≠(x+1,y))
    (white : (run s (i+1)).pos=(x,y) → (run s (i+1)).board (x,y)=false) :
    (run s (i+2)).pos≠(x,y+1) := by
  intro h
  have move₂ := move_into s (i+1)
  rw [h] at move₂
  have d : ∀ a b, tax a=1 → turn b a=.north ∨ turn b a=.south := by
    intro a b;cases a <;> cases b <;> decide
  have n := d _ (readColor s (i+1)) e
  rw [turn_into] at n
  rcases n with m|m <;> rw [m] at move₂ <;> simp only [move,Prod.mk.injEq] at move₂
  · have p : (run s (i+1)).pos=(x,y) := by apply Prod.ext <;> simp only <;> omega
    have a := horizontal p e right
    have b : Pin s (i+2) (x,y-1) .south := a.next (white p)
    exact absurd (m.symm.trans b.face) (by decide)
  exact above (by apply Prod.ext <;> simp only <;> omega)

theorem above (e : tax (run s (i+1)).dir=1)
    (right : (run s i).pos≠(x+1,y)) (left : (run s i).pos≠(x-1,y)) :
    (run s (i+1)).pos≠(x,y) := fun h => left (Spar.prior (horizontal h e right))

#print axioms blocked
#print axioms above
end LangtonsAnt.Pigment.Boom
