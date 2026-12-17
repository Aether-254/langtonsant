import TopsailLedger

/-!
# Exact terminal charges and common envelope

The secondary allowance is not added to the primary allowance.
Either one edge or two are left unpaid after a settled prefix.
-/
namespace LangtonsAnt.Pigment.Topsail
open Palette Inlet Tack
open Skate (balance Trailing change)
set_option maxHeartbeats 790000
variable {f : FiniteState} {r : Direction} {o p q : Point}
  {K c d e t u v w : Nat}

theorem trailing (h : Trailing f r c t o u p w)
    (a : Rule f K c d e) (b : (K:Int)<Bight.level r o) :
    balance c r t o≤balance c r u p+2*(d:Int) := by
  obtain ⟨j,q,k,v,s,_,_,x⟩ := h
  have low := v.ends.2.2
  have cost := a.floor (by omega) s
  have g := change s c
  omega

theorem secondary (h : Double f r c e t o u p w) :
    balance c r t o≤balance c r u p+2*(e:Int) := by
  obtain ⟨i,x,m,l,y,_,a₁,a₂,_,_,_,cost,settled,_⟩ := h
  have b₁ := change a₁ c
  have b₂ := change a₂ c
  omega

structure Cap (f : FiniteState) (K c d : Nat) : Prop where
  high : 2*(radius f:Int)+3≤K
  bound : ∀ {r t o u p w}, Train f.toState r t o u p w → (K:Int)<Bight.level r o →
    (c:Int)*(Bight.level r p-Bight.level r o) ≤ 2*((u:Int)-t)+2*(d:Int)

theorem Rule.cap (a : Rule f K c d e) (l : e≤d) : Cap f K c d where
  high := a.high
  bound := by
    intro r t o u p w z b
    rw [Int.mul_sub]
    rcases a.terminal z b with h|h|h
    · unfold balance at h;omega
    · have v := trailing h a b
      unfold balance at v;omega
    have v := secondary h
    unfold balance at v;omega

#print axioms trailing
#print axioms secondary
#print axioms Rule.cap
end LangtonsAnt.Pigment.Topsail
