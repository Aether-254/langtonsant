import TopsailState

/-!
# Inductive accounting on actual trains

Each extra span is consumed exactly once. A pending pair
must settle with this span and cannot start another charge.
-/
namespace LangtonsAnt.Pigment.Topsail
open Palette Inlet Tack
open Skate (balance Trailing change)
set_option maxHeartbeats 790000
variable {f : FiniteState} {r : Direction} {o p q : Point}
  {K c d e t u v w : Nat}

theorem Rule.terminal (a : Rule f K c d e) (z : Train f.toState r t o u p w)
    (b : (K:Int)<Bight.level r o) :
    balance c r t o≤balance c r u p ∨ Trailing f r c t o u p w ∨ Double f r c e t o u p w := by
  have h := a.high
  induction z with
  | start => exact .inl (Int.le_refl _)
  | @step j q u p k before y rise ih =>
    have l := before.ends.2.2
    have s : Span f r j u q p := ⟨⟨before.ends.2.1,by omega⟩,y,rise⟩
    have g := change s c
    rcases ih with settled|⟨i,v,m,prefixTrain,shortSpan,eq,small,settled⟩|
      ⟨i,x,m,l,y,_,a₁,a₂,_,_,_,_,settled,pay⟩
    · by_cases x : u<j+c
      · exact .inr (.inl ⟨j,q,k,before,s,rfl,x,settled⟩)
      exact .inl (by omega)
    · have low := prefixTrain.ends.2.2
      have y := change shortSpan c
      by_cases v₂ : i+2*c≤u
      · exact .inl (by omega)
      rcases a.cover (by omega) shortSpan small s with x|⟨fee,pay⟩
      · exact False.elim (v₂ x)
      exact .inr (.inr ⟨i,v,m,j,q,prefixTrain,shortSpan,s,by rw [eq],small,
        Nat.lt_of_not_le v₂,fee,settled,pay⟩)
    have b₁ := change a₁ c
    have b₂ := change a₂ c
    have total := pay s
    exact .inl (by omega)

#print axioms Rule.terminal
end LangtonsAnt.Pigment.Topsail
