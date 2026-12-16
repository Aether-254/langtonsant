import ReeveBare
import ReeveTen

/-!
# The unconditional 52-update pair bound

The 10 and 18 cases need different proofs. No receiver or
augmentation hypothesis appears in the bound or in the tariff.
-/
namespace LangtonsAnt.Pigment.Reeve
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem pair (z : Span f r t u o p) (l : u<t+26) (w : Span f r u v p q) :
    t+52≤v ∧ u+34≤v := by
  have g := Mast.parity z
  have b := next z (by omega) w
  refine ⟨?_,b⟩
  rcases Wake.roster z with ⟨_,a,_⟩|⟨_,_,a,_⟩|⟨_,_,a,_⟩|⟨_,a⟩
  · have h := gap z a w;omega
  · omega
  · omega
  omega

#print axioms pair
end LangtonsAnt.Pigment.Reeve
