import SparPair
import SkateBounds

/-!
# All finite first-record trains pay 24, up to a single last gap

No receiver exclusion is needed. Only an unmatched final short
gap can incur debt, at most fourteen updates.
-/
namespace LangtonsAnt.Pigment.SparRate
open Inlet Tack Palette
open Skate (Trailing balance)
set_option maxHeartbeats 835000
variable {f : FiniteState} {r : Direction} {o p : Point}
  {t u w : Nat}

theorem terminal (z : Train f.toState r t o u p w)
    (b : 2*(radius f:Int)+3<Bight.level r o) :
    balance 24 r t o≤balance 24 r u p ∨ Trailing f r 24 t o u p w := by
  induction z with
  | start => exact .inl (Int.le_refl _)
  | @step j q u p k before y rise ih =>
    have l := before.ends.2.2
    have s : Span f r j u q p := ⟨⟨before.ends.2.1,by omega⟩,y,rise⟩
    have g := Skate.change s 24
    rcases ih with settled|⟨i,v,m,_,shortSpan,_,small,settled⟩
    · by_cases x : u<j+24
      · exact .inr ⟨j,q,k,before,s,rfl,x,settled⟩
      exact .inl (by omega)
    have pay := (Spar.pair shortSpan small s).1
    have y := Skate.change shortSpan 24
    exact .inl (by omega)

theorem account (z : Train f.toState r t o u p w)
    (b : 2*(radius f:Int)+3<Bight.level r o) :
    12*(Bight.level r p-Bight.level r o)≤(u:Int)-t ∨
      (∃ j q, t≤j ∧ Span f r j u q p ∧
        (u=j+10 ∨ u=j+18 ∨ u=j+20 ∨ u=j+22) ∧
        12*(Bight.level r p-Bight.level r o)≤(j:Int)-t+24) := by
  rcases terminal z b with h|⟨j,q,k,v,s,_,x,h⟩
  · unfold balance at h;omega
  have y : t≤j := by
    by_cases a : Bight.level r o=Bight.level r q
    · exact Nat.le_of_eq (Tack.unique v.ends.1 v.ends.2.1 a).1
    have l := v.ends.2.2
    exact Nat.le_of_lt (Cairn.earlier v.ends.1 v.ends.2.1 (by omega))
  have l := s.rise
  unfold balance at h
  refine .inr ⟨j,q,y,s,?_,by omega⟩
  have y := Mast.parity s
  rcases Wake.roster s with ⟨_,a,_⟩|⟨_,_,a,_⟩|⟨_,_,a,_⟩|⟨_,a⟩ <;> omega

theorem bound (z : Train f.toState r t o u p w)
    (b : 2*(radius f:Int)+3<Bight.level r o) :
    12*(Bight.level r p-Bight.level r o)≤(u:Int)-t+14 := by
  rcases account z b with h|⟨j,_,_,_,x,h⟩ <;> omega

theorem steps (z : Train f.toState r t o u p w)
    (b : 2*(radius f:Int)+3<Bight.level r o) (n : Nat)
    (h : Bight.level r p=Bight.level r o+2*(n:Int)) :
    t+24*n≤u+14 := by
  have y := bound z b
  omega

#print axioms terminal
#print axioms account
#print axioms bound
#print axioms steps
end LangtonsAnt.Pigment.SparRate
