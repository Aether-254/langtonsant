import BallastRate

/-!
# Terminal status of any weighted first-record train

A last unpaid gap always follows a settled actual prefix.
If another record occurs, the next gap closes the pair and
cannot simultaneously start a second charge.
-/
namespace LangtonsAnt.Pigment.Ballast
open Palette Inlet Tack
open Cairn (chart)
open Wake (tax)
set_option maxHeartbeats 820000
variable {f : FiniteState} {s : State} {r : Direction} {o p q : Point}
  {K n i j t u v d : Nat} {H : Int}

def Last (f : FiniteState) (r : Direction) (t : Nat) (o : Point)
    (u : Nat) (p : Point) (d : Nat) :=
  ∃ j q k, Train f.toState r t o j q k ∧ Span f r j u q p ∧ d=k+debt r q p ∧
    u<j+28 ∧ score r q-score r o≤(j:Int)-t

theorem Rule.terminal (a : Rule f K) (z : Train f.toState r t o u p d)
    (b : (K:Int)<Bight.level r o) :
    score r p-score r o≤(u:Int)-t ∨ Last f r t o u p d := by
  have h := a.high
  induction z with
  | start => exact .inl (by omega)
  | @step j q u p k before y rise ih =>
    have l := before.ends.2.2
    have s : Span f r j u q p := ⟨⟨before.ends.2.1,by omega⟩,y,rise⟩
    rcases ih with settled|⟨i,v,m,prefixTrain,shortSpan,_,small,settled⟩
    · by_cases x : u<j+28
      · exact .inr ⟨j,q,k,before,s,rfl,x,settled⟩
      have pay := Keelson.singleton s (by omega)
      left;unfold score at settled ⊢;omega
    have low := prefixTrain.ends.2.2
    have pay := a.two (by omega) shortSpan small s
    exact .inl (by omega)

theorem Rule.law (a : Rule f K) : Law f K where
  high := a.high
  train := by
    intro r t o u p d z b
    rcases a.terminal z b with h|⟨j,q,k,v,s,_,_,h⟩
    · omega
    have low := v.ends.2.2
    have cost := a.one (by omega) s
    omega

#print axioms Rule.terminal
#print axioms Rule.law
end LangtonsAnt.Pigment.Ballast
