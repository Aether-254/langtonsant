import SkateRate

/-!
# A ledger with at most one unpaired gap

A start is always settled. If a block is not settled, deleting
its last edge leaves an actual settled prefix train, and its
last edge was a short gap. The next edge retires the entire debt.
-/
namespace LangtonsAnt.Pigment.Skate
open Inlet Tack Palette
set_option maxHeartbeats 830000
variable {f : FiniteState} {r : Direction} {o p q : Point}
  {K c d t u v w : Nat}

def balance (c : Nat) (r : Direction) (t : Nat) (o : Point) : Int :=
  2*(t:Int)-(c:Int)*Bight.level r o

theorem change (z : Span f r t u o p) (c : Nat) :
    balance c r t o + 2*(u:Int) = balance c r u p + 2*(t:Int) + 2*(c:Int) := by
  unfold balance
  rw [z.rise,Int.mul_add,Int.mul_comm (c:Int) 2]
  omega

def Trailing (f : FiniteState) (r : Direction) (c t : Nat) (o : Point)
    (u : Nat) (p : Point) (w : Nat) :=
  ∃ j q k, Train f.toState r t o j q k ∧ Span f r j u q p ∧ w=k+debt r q p ∧
    u<j+c ∧ balance c r t o≤balance c r j q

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
    have pay := (a.pair (by omega) shortSpan s small).2.2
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

#print axioms change
#print axioms Rule.terminal
#print axioms Rule.bound
end LangtonsAnt.Pigment.Skate
