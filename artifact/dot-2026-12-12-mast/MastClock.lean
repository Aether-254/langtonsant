import WakeBelow

/-!
# Every repeated site costs a multiple of four updates

Subtracting the horizontal-heading bit from twice the x-coordinate
makes a clock advancing by one mod four. This holds for any input,
not only for a translating trajectory.
-/
namespace LangtonsAnt.Pigment.Mast
open Inlet Tack
open Wake (tax)
set_option maxHeartbeats 730000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point}
  {t u i j : Nat}

def tick (s : State) := 2*s.pos.1-tax s.dir

theorem clock (s : State) (n : Nat) :
    tick (run s n)%4=(tick s+n)%4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    unfold tick at ih ⊢
    rw [←move_into s n,←turn_into s n]
    cases d : (run s n).dir <;> rw [d] at ih <;> cases readColor s n <;>
      simp only [move,turn,Direction.right,Direction.left,tax,Direction.horizontal,
        Bool.false_eq_true,↓reduceIte] at ih ⊢ <;> omega

#print axioms clock
end LangtonsAnt.Pigment.Mast
