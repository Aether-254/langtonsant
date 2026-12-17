import TopsailBound

/-!
# A 27-update tariff from the three local alternatives

The receipt hypothesis only requires an additional span when
that actual span exists. In particular a train ending in the
short pair itself can carry two unpaid updates.
-/
namespace LangtonsAnt.Pigment.Topsail
open Palette Inlet Tack
open Skate (balance Trailing change)
set_option maxHeartbeats 790000
variable {f : FiniteState} {r : Direction} {o p q : Point}
  {K c d e t u v w : Nat}

def Costs (f : FiniteState) :=
  ∀ {r t u v o p q}, Span f r t u o p → u<t+28 → Span f r u v p q →
    t+56≤v ∨ (u=t+10 ∧ v=u+44) ∨
      (u=t+10 ∧ v=u+42 ∧ ∀ {j b}, Span f r v j q b → t+90≤j)

theorem tariff (a : Costs f) : Rule f (2*radius f+3) 27 17 2 where
  high := by omega
  floor := by
    intro r t u o p h z
    rcases Wake.roster z with ⟨_,a,_⟩|⟨_,_,a,_⟩|⟨_,_,a,_⟩|⟨_,a⟩ <;> omega
  cover := by
    intro r t u v o p q h z l y
    rcases a z (by omega) y with x|⟨i,j⟩|⟨i,j,paid⟩
    · exact .inl (by omega)
    · exact .inl (by omega)
    refine .inr ⟨by omega,?_⟩
    intro n b h
    have v := paid h
    omega

theorem owing (a : Costs f) (z : Double f r 27 2 t o u p w) :
    ∃ i x k j y, Train f.toState r t o i x k ∧ Span f r i j x y ∧ Span f r j u y p ∧
      w=k+debt r x y+debt r y p ∧ j=i+10 ∧ u=j+42 ∧ balance 27 r t o≤balance 27 r i x ∧
      ∀ {v q}, Span f r u v p q → i+90≤v := by
  obtain ⟨i,x,k,j,y,h,z₁,z₂,g,l,m,_,settled,_⟩ := z
  rcases a z₁ (by omega) z₂ with q|⟨b,c⟩|⟨b,c,pay⟩
  · omega
  · omega
  exact ⟨i,x,k,j,y,h,z₁,z₂,g,b,c,settled,pay⟩

#print axioms tariff
#print axioms owing
end LangtonsAnt.Pigment.Topsail
