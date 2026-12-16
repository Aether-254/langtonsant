import RudderContacts

/-!
# A short jump leaves a compulsory twenty-eight-step delay

The antecedent is a pair of records, not an assertion that any
other record exists. The waiting statement forbids every visit
to or above the next diagonal in the indicated time window.
-/
namespace LangtonsAnt.Pigment.Rudder
open Inlet Sluice Tack
set_option maxHeartbeats 800000
variable {f : FiniteState} {r : Direction} {o p q : Point}
  {t u v n : Nat}

theorem cleared (z : Span f r t (n+3) o p) (l : n+3<t+22) (x : Int) :
    upperHits (normalize r p f.toState) n x=0 ↔ x≠1 ∧ (x≠0 ∨ n+3≠t+20) := by
  have a : 0<upperHits (normalize r p f.toState) n x ↔ x=1 ∨ (x=0 ∧ n+3=t+20) := by
    rw [upperHits,positive,←contacts z l x]
    simp only [Inlet.here]
    exact ⟨fun ⟨i,b,h⟩ => ⟨i,by omega,h⟩,fun ⟨i,b,h⟩ => ⟨i,by omega,h⟩⟩
  omega

theorem footprint (z : Span f r t u o p) (l : u<t+22) :
    Ready f.toState u r p ∧
    (∀ x, x<0 ∨ 3≤x → profile f.toState u r p x=0) ∧
    (profile f.toState u r p 0=0 ↔ u≠t+20) ∧
    (Sill.Vacant f.toState u r p ↔ u≠t+20) := by
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  rw [Ready,normalized,←space_iff]
  have c := cleared z l
  refine ⟨e.three.mpr ((c 2).mpr (by omega)),?_,?_,?_⟩
  · intro x h
    exact (e.hole (by omega : x≠2)).mpr ⟨(c x).mpr (by omega),(c (x-1)).mpr (by omega)⟩
  · rw [histogram,e.hole (by decide : (0:Int)≠2)]
    change (upperHits _ _ 0=0 ∧ upperHits _ _ (0-1)=0) ↔ _
    rw [c,c]
    omega
  rw [Space,c,c]
  exact ⟨fun h => by have w := h.1;omega,
    fun h => ⟨by omega,by omega,fun j b => (c j).mpr (by omega)⟩⟩

theorem delay (z : Span f r t u o p) (l : u<t+22) :
    Yard.Delay (viewed f.toState u r p) 28 := by
  obtain ⟨a,b,_⟩ := footprint z l
  have v := b 3 (.inr (by decide))
  rcases fork z.high a with ⟨_,d⟩|h|⟨h,_⟩
  · exact d
  · omega
  omega

theorem next (z : Span f r t u o p) (l : u<t+22) (w : Span f r u v p q) :
    u+28≤v := Yard.wait_for w (delay z l)

#print axioms cleared
#print axioms footprint
#print axioms delay
#print axioms next
end LangtonsAnt.Pigment.Rudder
