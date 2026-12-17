import NoisySum

/-!
# Uniform lower bounds with independently variable starts and observers
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel Cost

variable {s : State} {p z : Box} {v : Point} {w : Nat → Bool}
  {T P d : Nat} {a : Weights}

theorem late (hh : HighwayFrom s T P v) (hp : 0<P) (z : Box) :
    ∃ H, ∀ a w d, Cycle w P → Floor s a v P w d →
      ∀ t≥H, ∀ k p, k*d≤spent a s z p w t (P*k)+2*d := by
  obtain ⟨U,R,h⟩ := lock ⟨T,P,v,hp,hh⟩ (anchor s)
  obtain ⟨V,_,_,he⟩ := event_schedule hh z.a z.b z.c z.d
  have hm (t : Nat) (ht : V≤t) : tally s z t P=mass v := by
    have hg := he t ht 1
    rw [Nat.mul_one,Nat.one_mul] at hg
    exact hg
  exact ⟨max U V,fun _ _ _ hw hf t ht k p => pay_late hf hw h hm p (by omega) (by omega) k⟩

/-- Even the number of fully discarded startup blocks can be chosen
independently of the two prices, target stream and proposed lower bound. -/
theorem uniform (hh : HighwayFrom s T P v) (hp : 0<P) (z : Box) :
    ∃ M, ∀ a w d, Cycle w P → Floor s a v P w d →
      ∀ k t p, k*d≤price a s z p w t (P*k)+(M+2)*d := by
  obtain ⟨H,he⟩ := late hh hp z
  let M := H/P+1
  have hM : H≤P*M := by
    have hh' := Nat.mod_add_div H P
    have hm := Nat.mod_lt H hp
    rw [show P*M=P*(H/P)+P by dsimp [M];rw [Nat.mul_succ]]
    omega
  refine ⟨M,fun a w d hw hf k t p => ?_⟩
  by_cases hm : M≤k
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
    have h := he a w d hw hf (t+P*M) (by omega) l p
    have hg := spent_le a s z p w t (P*(M+l))
    have hc : Cycle w (P*M) := fun i => hw.mul i M
    rw [Nat.mul_add,spent_add a s z p hc] at hg
    rw [Nat.add_mul M l d,Nat.mul_add P M l,Nat.add_mul M 2 d]
    omega
  have h := Nat.mul_le_mul_right d (show k≤M+2 by omega)
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.late
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.uniform
