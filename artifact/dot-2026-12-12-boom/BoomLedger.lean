import SkateBalance

/-!
# Composable pair tariffs for consecutive first-record spans

The floor only charges an unmatched final gap. Every gap shorter
than c is paid together with its successor if that successor
exists. No assertion on the debt in the other coordinate is used.
-/
namespace LangtonsAnt.Pigment.BoomRate
open Palette Inlet Tack
open Skate (balance Trailing change)
set_option maxHeartbeats 790000
variable {f : FiniteState} {r : Direction} {o p q : Point}
  {K c d t u v w : Nat}

structure Rule (f : FiniteState) (K c d : Nat) : Prop where
  high : 2*(radius f:Int)+3≤K
  floor : ∀ {r t u o p}, (K:Int)<Bight.level r o → Span f r t u o p → t+c≤u+d
  pair : ∀ {r t u v o p q}, (K:Int)<Bight.level r o →
    Span f r t u o p → u<t+c → Span f r u v p q → t+2*c≤v

theorem Rule.terminal (a : Rule f K c d) (z : Train f.toState r t o u p w)
    (b : (K:Int)<Bight.level r o) :
    balance c r t o≤balance c r u p ∨ Trailing f r c t o u p w := by
  have h := a.high
  induction z with
  | start => exact .inl (Int.le_refl _)
  | @step j q u p k before y rise ih =>
    have l := before.ends.2.2
    have s : Span f r j u q p := ⟨⟨before.ends.2.1,by omega⟩,y,rise⟩
    have g := change s c
    rcases ih with settled|⟨i,v,m,prefixTrain,shortSpan,_,small,settled⟩
    · by_cases x : u<j+c
      · exact .inr ⟨j,q,k,before,s,rfl,x,settled⟩
      exact .inl (by omega)
    have low := prefixTrain.ends.2.2
    have pay := a.pair (by omega) shortSpan small s
    have y := change shortSpan c
    exact .inl (by omega)

theorem Rule.bound (a : Rule f K c d) (z : Train f.toState r t o u p w)
    (b : (K:Int)<Bight.level r o) :
    (c:Int)*(Bight.level r p-Bight.level r o) ≤ 2*((u:Int)-t)+2*(d:Int) := by
  rw [Int.mul_sub]
  rcases a.terminal z b with h|⟨j,q,k,v,s,_,_,h⟩
  · unfold balance at h;omega
  have low := v.ends.2.2
  have cost := a.floor (by omega) s
  have g := change s c
  unfold balance at h g
  omega

#print axioms Rule.terminal
#print axioms Rule.bound
end LangtonsAnt.Pigment.BoomRate
