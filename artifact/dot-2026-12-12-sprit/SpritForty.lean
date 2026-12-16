import SpritExtent
import BoomPair

/-!
# Eliminating a 38-update successor

Use the actual first passage to keep the penultimate elevated
layer out of the trace at index 33.
-/
namespace LangtonsAnt.Pigment.Sprit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem forty (z : Span f r t u o p) (l : u=t+18) (w : Span f r u v p q) :
    u+40≤v := by
  have b := gap z l w
  have c := Mast.parity w
  apply Nat.le_of_not_gt
  intro m
  apply Boom.impossible (extent z l) (Spar.anchor (j:=36) w (by omega)).1
  intro h
  have a := Boom.underLevel (i:=33) w (by omega)
  rw [h] at a
  exact absurd a (by decide)


#print axioms forty
end LangtonsAnt.Pigment.Sprit
