import SkateBalance

/-!
# Settlements with one or two pending gaps

A short first gap either settles at once with its successor,
or requires a third gap. In the latter case the secondary debt
is bounded by e, and the first two gaps remain identifiable.
-/
namespace LangtonsAnt.Pigment.Topsail
open Palette Inlet Tack
open Skate (balance Trailing change)
set_option maxHeartbeats 790000
variable {f : FiniteState} {r : Direction} {o p q : Point}
  {K c d e t u v w : Nat}

structure Rule (f : FiniteState) (K c d e : Nat) : Prop where
  high : 2*(radius f:Int)+3≤K
  floor : ∀ {r t u o p}, (K:Int)<Bight.level r o → Span f r t u o p → t+c≤u+d
  cover : ∀ {r t u v o p q}, (K:Int)<Bight.level r o →
    Span f r t u o p → u<t+c → Span f r u v p q →
      t+2*c≤v ∨ (t+2*c≤v+e ∧ ∀ {j b}, Span f r v j q b → t+3*c≤j)

/-- Two pending gaps after a settled prefix. The next gap, if
present, completes this triple and cannot also open a new one. -/
def Double (f : FiniteState) (r : Direction) (c e t : Nat) (o : Point)
    (u : Nat) (p : Point) (w : Nat) :=
  ∃ i x k j y, Train f.toState r t o i x k ∧
    Span f r i j x y ∧ Span f r j u y p ∧ w=k+debt r x y+debt r y p ∧
    j<i+c ∧ u<i+2*c ∧ i+2*c≤u+e ∧ balance c r t o≤balance c r i x ∧
    ∀ {v q}, Span f r u v p q → i+3*c≤v

#print axioms Rule.mk
#print axioms Double
end LangtonsAnt.Pigment.Topsail
