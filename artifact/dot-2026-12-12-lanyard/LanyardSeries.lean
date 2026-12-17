import LanyardCuts
import TackPotential

/-!
# Consecutive high first-east records

Both times and positions refer to actual first arrivals in one
fixed quarter-turn chart, including every intervening eligible
level. Neither coordinate is assumed monotone.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

open Inlet Tack Palette
variable {f : FiniteState} {r : Direction} {p o q : Point} {x : Nat → Point}
  {t u v : Nat}

def Series (f : FiniteState) (r : Direction) (τ : Nat → Nat) (x : Nat → Point) :=
  ∀ i, Span f r (τ i) (τ (i+1)) (x i) (x (i+1))

theorem Series.level (z : Series f r τ x) (i : Nat) :
    Bight.level r (x i)=Bight.level r (x 0)+2*(i:Int) := by
  induction i with
  | zero => simp
  | succ i ih => rw [(z i).rise,ih];omega

/-- A local certificate for the settled greedy tariff.
This requires the exact cheap-pair roster, not just a total
28-per-gap upper envelope on the speed. -/
structure Prices (f : FiniteState) : Prop where
  low : ∀ {r t u o p}, Span f r t u o p → t+10≤u
  cover : ∀ {r t u v o p q}, Span f r t u o p → u<t+28 → Span f r u v p q →
    t+56≤v ∨ (u=t+10 ∧ v=u+42 ∧ ∀ {j b}, Span f r v j q b → t+90≤j)
  pair : ∀ {r t u v o p q}, Span f r t u o p → u<t+28 → Span f r u v p q →
    v=t+56 → u=t+10 ∨ u=t+22

#print axioms Series.level
#print axioms Prices.mk
end LangtonsAnt.Pigment.Lanyard
