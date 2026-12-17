import SpritVerified
import PennonPair

/-!
# The complete sub-28 pair alternatives

If the first gap is below 28, a pair costing under 56
must have exactly the two displayed lengths. The first
exceptional pair forces 90 over any three consecutive spans.
-/
namespace LangtonsAnt.Pigment.Topsail
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}



def Handoff (f : FiniteState) :=
  ∀ {r t u v j o p q b}, Span f r t u o p → u=t+10 →
    Span f r u v p q → v=u+42 → Span f r v j q b → v+38≤j

theorem pair (delay : Handoff f) (z : Span f r t u o p) (l : u<t+28) (w : Span f r u v p q) :
    t+56≤v ∨
    (u=t+10 ∧ v=u+44) ∨
    (u=t+10 ∧ v=u+42 ∧ ∀ {j b}, Span f r v j q b → t+90≤j) := by
  rcases Wake.roster z with ⟨_,a,_⟩|⟨_,_,a,_⟩|⟨_,_,a,_⟩|⟨_,a⟩
  · have h := Reeve.gap z a w
    have m := Mast.parity w
    by_cases g : v=u+42
    · refine .inr (.inr ⟨a,g,?_⟩)
      intro j b y
      have k := delay z a w g y
      omega
    by_cases b : v=u+44
    · exact .inr (.inl ⟨a,b⟩)
    exact .inl (by omega)
  · have h := Sprit.forty_two z a w
    exact .inl (by omega)
  · have h := Pennon.gap z a w
    exact .inl (by omega)
  exact .inl (Brail.pair z l w a)

#print axioms pair
end LangtonsAnt.Pigment.Topsail
