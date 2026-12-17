import LanyardSeries
import KeelsonAxis

/-!
# Coordinate of a single exact gap

This uses only the signed horizontal inequality for a gap
of length at least 28 and the pivot congruence.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

open Inlet Tack Palette
variable {f : FiniteState} {r : Direction} {p o q : Point} {x : Nat → Point}
  {t u v : Nat}

theorem delta (z : Span f r t u o p) (h : u=t+28) :
    X r p≤X r o ∧ (X r p-X r o)%2=0 ∧ Y r o+2≤Y r p := by
  have m := Keelson.large z (by omega)
  have y := (Keelson.credit z).1
  have b := z.rise
  rw [coordinates,coordinates] at b
  omega

#print axioms delta
end LangtonsAnt.Pigment.Lanyard
