import KeelsonBare

/-!
# Two-span cost for a 24 or 26 lead

Only the second span uses the three-count receipt. The
mod-four coordinate identity constrains the preceding move.
-/
namespace LangtonsAnt.Pigment.Keelson
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v D : Nat} {x y : Int}

theorem extra (z : Span f r t u o p) (l : u<t+28) (w : Span f r u v p q)
    (b : Jib.Bare f.toState u r p) (a : t+24≤u) :
    2*(X r q-X r o)+56≤(v:Int)-t := by
  have h := cap z
  have k := (credit z).1
  have m := reserve w b
  omega

#print axioms extra
end LangtonsAnt.Pigment.Keelson
