import SparThirty
import SparCenter
import SparOuter

/-!
# The 48-step pair inequality

Every gap below 24 is followed, if at all, by a gap of at
least 30. In the shortest (10-step) case the sharper 38 bound
is used. No two-mark edit or receiver exclusion is assumed.
-/
namespace LangtonsAnt.Pigment.Spar
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

theorem gap (z : Span f r t u o p) (l : u=t+10) (w : Span f r u v p q) : u+38≤v := by
  have e := Tern.gap z l w
  have h := Mast.parity w
  have a := receipt z (by omega)
  have y := Tern.receipt z l
  have g := guard y
  have b := remote y.pass
  apply Nat.le_of_not_gt
  intro c
  by_cases x : v=u+32+2
  · exact outer a g b (anchor w x).1
  have d : v=u+34+2 := by omega
  have i := (anchor w d).1.center (g.trace a) (by decide) (by decide)
  exact center g b i (middle (i:=32) w d (by decide) a.early i.atP)

theorem pair (z : Span f r t u o p) (l : u<t+24) (w : Span f r u v p q) :
    t+48≤v ∧ u+30≤v := by
  have a := thirty z l w
  refine ⟨?_,a⟩
  rcases Wake.roster z with ⟨_,b,_⟩|⟨_,_,b,_⟩|⟨_,_,b,_⟩|⟨_,b⟩
  · have h := gap z b w;omega
  · omega
  · omega
  omega

#print axioms gap
#print axioms pair
end LangtonsAnt.Pigment.Spar
