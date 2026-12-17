import LanyardSeries
import SpritVerified
import PennonPair

/-!
# The only possible equality pairs

Among leads shorter than 28, the eighteen branch costs at
least 60 with its successor and the twenty branch at least 58.
Every lead from 24 onward in this range costs at least 58.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

open Inlet Tack Palette
variable {f : FiniteState} {r : Direction} {p o q : Point} {x : Nat → Point}
  {t u v : Nat}

theorem low (z : Span f r t u o p) : t+10≤u := by
  rcases Wake.roster z with ⟨_,a,_⟩|⟨_,_,a,_⟩|⟨_,_,a,_⟩|⟨_,a⟩ <;> omega

theorem exact_pair (z : Span f r t u o p) (l : u<t+28) (w : Span f r u v p q)
    (b : v=t+56) : u=t+10 ∨ u=t+22 := by
  rcases Wake.roster z with ⟨_,a,_⟩|⟨_,_,a,_⟩|⟨_,_,a,_⟩|⟨_,a⟩
  · exact .inl a
  · have h := Sprit.forty_two z a w
    omega
  · have h := Pennon.gap z a w
    omega
  have h := Brail.next z l w
  omega

#print axioms low
#print axioms exact_pair
end LangtonsAnt.Pigment.Lanyard
