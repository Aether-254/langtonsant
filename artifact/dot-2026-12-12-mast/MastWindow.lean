import MastResult

/-!
# The complete trigger obstruction through 23

All short gaps force a long next wait, including 22. The 20 gap
is the sole short case in which SILL is unavailable at the next
record. These are local tests; their absence does not imply the
nonexistence of a two-mark completion.
-/
namespace LangtonsAnt.Pigment.Mast
open Inlet Sluice Tack
set_option maxHeartbeats 720000
variable {f : FiniteState} {r : Direction} {o p q : Point}
  {t u v : Nat}

theorem frontier (z : Span f r t u o p) (l : u<t+24) :
    Ready f.toState u r p ∧ (∀ x, 3≤x → profile f.toState u r p x=0) ∧
    (Sill.Vacant f.toState u r p ↔ u≠t+20) := by
  by_cases h : u<t+22
  · obtain ⟨a,b,_,d⟩ := Rudder.footprint z h
    exact ⟨a,fun x m => b x (.inr m),d⟩
  have y := parity z
  obtain ⟨a,b,d⟩ := footprint z (by omega)
  exact ⟨a,b,iff_of_true d (by omega)⟩

theorem delay (z : Span f r t u o p) (l : u<t+24) :
    Yard.Delay (viewed f.toState u r p) 28 := by
  obtain ⟨a,b,_⟩ := frontier z l
  have v := b 3 (by decide)
  rcases Rudder.fork z.high a with ⟨_,d⟩|h|⟨h,_⟩
  · exact d
  · omega
  omega

theorem next (z : Span f r t u o p) (l : u<t+24) (w : Span f r u v p q) :
    u+28≤v := Yard.wait_for w (delay z l)

theorem cofinal (h : ∀ K : Nat, ∃ r t u o p, (K:Int)<Bight.level r o ∧
    Span f r t u o p ∧ u<t+24 ∧ u≠t+20) : Quay.Direct f 2 := by
  apply Sill.Frequent.direct
  intro K
  obtain ⟨r,t,u,o,p,b,z,l,w⟩ := h K
  have y := z.rise
  exact ⟨u,r,p,by omega,z.last,.inr ((frontier z l).2.2.mpr w)⟩

theorem obstruction (a : ¬Quay.Direct f 2) :
    ∃ K : Nat, ∀ r t u o p, (K:Int)<Bight.level r o → Span f r t u o p → u<t+24 → u=t+20 := by
  apply Classical.byContradiction
  intro h
  apply a
  apply cofinal
  intro K
  apply Classical.byContradiction
  intro c
  exact h ⟨K,fun r t u o p b z l => Classical.byContradiction fun y =>
    c ⟨r,t,u,o,p,b,z,l,y⟩⟩

#print axioms frontier
#print axioms delay
#print axioms next
#print axioms cofinal
#print axioms obstruction
end LangtonsAnt.Pigment.Mast
