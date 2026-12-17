import KeelsonExtra

/-!
# Local pair costs and the terminal allowance

The only sub-28 lengths needed here are 20, 24 and 26.
Each 20 needs a 36-or-longer actual successor with the
three-count receipt, while the other lengths need only
the receipt. No successor is required for the single-gap bound.
-/
namespace LangtonsAnt.Pigment.Keelson
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v D : Nat} {x y : Int}

def Eligible (t u : Nat) := u=t+20 ∨ t+24≤u

theorem floor (z : Span f r t u o p) (a : Eligible t u) :
    2*(X r p-X r o)+28≤(u:Int)-t+8 := by
  have h := cap z
  have b := (credit z).1
  unfold Eligible at a
  omega

theorem pair (z : Span f r t u o p) (a : Eligible t u) (l : u<t+28)
    (w : Span f r u v p q) (b : Jib.Bare f.toState u r p) (g : u=t+20 → u+36≤v) :
    2*(X r q-X r o)+56≤(v:Int)-t := by
  rcases a with h|h
  · have j := full w b (g h)
    have k := four z (by omega) (by omega)
    omega
  exact extra z l w b h

#print axioms floor
#print axioms pair
end LangtonsAnt.Pigment.Keelson
