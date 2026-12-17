import LanyardWindow
import MastTick

/-!
# Every nonexact completed block costs at least two extra updates

All actual first-east spans have even length. A greedy triple
pays at least six extra updates; the uniform fee only needs two.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

open Inlet Tack Palette
variable {f : FiniteState} {r : Direction} {p o q : Point} {x : Nat → Point}
  {t u v : Nat}

theorem Block.fee (z : Block f r τ x N) (a : Prices f) (l : advance τ i≤N) :
    Tile τ i ∨ pay τ i+2≤pay τ (advance τ i) := by
  have h := step τ i
  have f₁ := z i (by omega)
  have p₁ := Mast.parity f₁
  unfold advance at l ⊢
  split at l
  next h₁ =>
    rw [ite_eq_left h₁]
    by_cases e : τ (i+1)=τ i+28
    · exact .inl (.inl e)
    right;unfold pay;omega
  next h₁ =>
    rw [ite_eq_right h₁]
    have f₂ := z.second (i:=i) (by split at l <;> omega)
    split at l
    next h₂ =>
      rw [ite_eq_left h₂]
      by_cases h₃ : τ (i+2)=τ i+56
      · rcases a.pair f₁ (by omega) f₂ h₃ with e|e
        · exact .inl (.inr (.inl ⟨e,by omega⟩))
        exact .inl (.inr (.inr ⟨e,by omega⟩))
      have p₂ := Mast.parity f₂
      right;unfold pay;omega
    next h₂ =>
      rw [ite_eq_right h₂]
      rcases a.cover f₁ (by omega) f₂ with u|⟨_,_,b⟩
      · omega
      have g := b (z.third l)
      right;unfold pay;omega

#print axioms Block.fee
end LangtonsAnt.Pigment.Lanyard
