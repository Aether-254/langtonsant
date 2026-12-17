import GaffDelay
import GaffLift
import GaffPerch

/-!
# Two remaining conditional outcomes for a ten–forty-two pair

No realization of that pair is assumed or concluded outside
the theorem's antecedents. Only the upper branch carries the
third-span charge here.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem residual (z : Span f r t u o p) (l : u=t+10) (w : Span f r u v p q)
    (d : v=u+42) :
    Pin (viewed f.toState u r p) 40 (0,0) .east ∨
      (q=place r p (-1,3) ∧ profile f.toState v r q 2=2 ∧ Eight (viewed f.toState v r q)) := by
  rcases perch (panel z l) (quiet w d) (Spar.anchor (j:=40) w (by omega)).1 with h|h
  · exact .inl h
  exact .inr (upper z l w d h)

theorem waiting {j : Nat} {b : Point} (z : Span f r t u o p) (l : u=t+10)
    (w : Span f r u v p q) (d : v=u+42) (h : Pin (viewed f.toState u r p) 40 (-2,2) .east)
    (y : Span f r v j q b) : v+38≤j := by
  obtain ⟨_,a,x⟩ := upper z l w d h
  exact delay y a x

#print axioms residual
#print axioms waiting
end LangtonsAnt.Pigment.Gaff
