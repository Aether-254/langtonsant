import HalyardPivot
import HalyardTurn
import GaffUpper

/-!
# Only the upper receipt survives the ten–forty-two pair

The central alternative is impossible. No realization or
additional-record existence follows: the delay theorem assumes
the third span as a separate premise.
-/
namespace LangtonsAnt.Pigment.Halyard
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)


theorem only (z : Span f r t u o p) (l : u=t+10) (w : Span f r u v p q)
    (d : v=u+42) :
    q=place r p (-1,3) ∧ profile f.toState v r q 2=2 ∧
      Gaff.Eight (viewed f.toState v r q) := by
  rcases Gaff.residual z l w d with h|h
  · have a := Gaff.panel z l
    have x := pivot (i:=38) w (by omega) (by decide) a.six h.atP
    exact False.elim (noCenter a (Gaff.quiet w d) h x)
  exact h

theorem delay {b : Point} (z : Span f r t u o p) (l : u=t+10)
    (w : Span f r u v p q) (d : v=u+42) (y : Span f r v j q b) : v+38≤j := by
  obtain ⟨_,a,x⟩ := only z l w d
  exact Gaff.delay y a x

#print axioms only
#print axioms delay
end LangtonsAnt.Pigment.Halyard
