import TopsailAssume

/-!
# Pair prices after excluding (10,44)

The (10,42) case leaves a secondary allowance of four updates,
not an additional four to be added to the single-gap allowance.
Any third gap closes this debt without another charge.
-/
namespace LangtonsAnt.Pigment.Rigging
open Palette Inlet Tack Topsail
set_option maxHeartbeats 790000
variable {f : FiniteState} {r : Direction} {o p : Point}
  {t u v w : Nat}

def No44 (f : FiniteState) :=
  ∀ {r t u v o p q}, Span f r t u o p → u=t+10 →
    Span f r u v p q → v≠u+44

theorem tariff (a : Costs f) (e : No44 f) : Rule f (2*radius f+3) 28 18 4 where
  high := by omega
  floor := by
    intro r t u o p h z
    rcases Wake.roster z with ⟨_,a,_⟩|⟨_,_,a,_⟩|⟨_,_,a,_⟩|⟨_,a⟩ <;> omega
  cover := by
    intro r t u v o p q h z l y
    rcases a z l y with x|⟨i,j⟩|⟨i,j,paid⟩
    · exact .inl x
    · exact False.elim (e z i y j)
    refine .inr ⟨by omega,?_⟩
    intro n b h
    have v := paid h
    omega

theorem owing (a : Costs f) (e : No44 f) (z : Double f r 28 4 t o u p w) :
    ∃ i x k j y, Train f.toState r t o i x k ∧ Span f r i j x y ∧ Span f r j u y p ∧
      w=k+debt r x y+debt r y p ∧ j=i+10 ∧ u=j+42 ∧
      Skate.balance 28 r t o≤Skate.balance 28 r i x ∧
      ∀ {v q}, Span f r u v p q → i+90≤v := by
  obtain ⟨i,x,k,j,y,h,z₁,z₂,g,l,m,_,settled,_⟩ := z
  rcases a z₁ l z₂ with q|⟨b,c⟩|⟨b,c,pay⟩
  · omega
  · exact False.elim (e z₁ b z₂ c)
  exact ⟨i,x,k,j,y,h,z₁,z₂,g,b,c,settled,pay⟩

#print axioms tariff
#print axioms owing
end LangtonsAnt.Pigment.Rigging
