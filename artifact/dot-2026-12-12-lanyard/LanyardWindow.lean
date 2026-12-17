import LanyardSeries

/-!
# Finite high-record windows

Only the first N spans are constrained. The times and points
at indices larger than N need not encode real records.
The deterministic cuts start at the first recorded arrival.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

open Inlet Tack Palette
variable {f : FiniteState} {r : Direction} {p o q : Point} {x : Nat → Point}
  {t u v : Nat}

def Block (f : FiniteState) (r : Direction) (τ : Nat → Nat) (x : Nat → Point) (N : Nat) :=
  ∀ i, i<N → Span f r (τ i) (τ (i+1)) (x i) (x (i+1))

theorem Block.level (z : Block f r τ x N) (l : i≤N) :
    Bight.level r (x i)=Bight.level r (x 0)+2*(i:Int) := by
  induction i with
  | zero => simp
  | succ i ih => rw [(z i (by omega)).rise,ih (by omega)];omega

theorem Block.second (z : Block f r τ x N) (h : i+2≤N) :
    Span f r (τ (i+1)) (τ (i+2)) (x (i+1)) (x (i+2)) := z (i+1) (by omega)

theorem Block.third (z : Block f r τ x N) (h : i+3≤N) :
    Span f r (τ (i+2)) (τ (i+3)) (x (i+2)) (x (i+3)) := z (i+2) (by omega)

theorem Block.end_debt (z : Block f r τ x N) (a : Prices f)
    (l : i≤N) (w : N<advance τ i) :
    (N=i ∧ pay τ i=pay τ N) ∨ (N=i+1 ∧ pay τ i≤pay τ N+18) ∨
      (N=i+2 ∧ pay τ i=pay τ N+4) := by
  by_cases h : N=i
  · exact .inl ⟨h,by rw [h]⟩
  have e := z i (by omega)
  by_cases h : N=i+1
  · have u := a.low e
    exact .inr (.inl ⟨h,by rw [h];unfold pay;omega⟩)
  unfold advance at w
  split at w
  · omega
  split at w
  · omega
  have m := z.second (i:=i) (by omega)
  rcases a.cover e (by omega) m with u|⟨b,c,_⟩
  · omega
  refine .inr (.inr ⟨by omega,?_⟩)
  rw [show N=i+2 by omega]
  unfold pay;omega

#print axioms Block.level
#print axioms Block.second
#print axioms Block.third
#print axioms Block.end_debt
end LangtonsAnt.Pigment.Lanyard
