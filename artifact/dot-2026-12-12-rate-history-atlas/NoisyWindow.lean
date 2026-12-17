import NoisyAtlas

/-!
# One startup time suffices for every joint multiplier
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Cost

variable {s : State} {v : Point} {T P : Nat}

theorem mass_mul (v : Point) (q : Nat) : mass (scalePoint v q)=q*mass v := by
  simp [scalePoint,mass,Int.natAbs_mul,Nat.mul_add]

/-- H is independent even of q, the number of physical periods in
one comparison panel. M can be chosen separately for every start t;
M = 0 suffices after H and M = H suffices at every t when q>0. -/
theorem allowance (hh : HighwayFrom s T P v) (hp : 0<P) (z : Box) :
    ∃ H, ∀ q a w d, Cycle w (P*q) → Floor s a (scalePoint v q) (P*q) w d →
      ∀ M t, H≤t+P*q*M → ∀ k p,
        k*d≤price a s z p w t (P*q*k)+(M+2)*d := by
  obtain ⟨U,R,h⟩ := lock ⟨T,P,v,hp,hh⟩ (anchor s)
  obtain ⟨V,_,_,he⟩ := event_schedule hh z.a z.b z.c z.d
  refine ⟨max U V,fun q a w d hw hf M t ht k p => ?_⟩
  have hm (b : Nat) (hb : V≤b) : tally s z b (P*q)=mass (scalePoint v q) := by
    rw [mass_mul]
    exact he b hb q
  by_cases hk : M≤k
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
    have g := pay_late hf hw h hm p (t:=t+P*q*M) (by omega) (by omega) l
    have hg := spent_le a s z p w t (P*q*(M+l))
    have hc : Cycle w (P*q*M) := fun i => hw.mul i M
    rw [Nat.mul_add,spent_add a s z p hc] at hg
    rw [Nat.add_mul M l d,Nat.mul_add (P*q) M l,Nat.add_mul M 2 d]
    omega
  have h := Nat.mul_le_mul_right d (show k≤M+2 by omega)
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.mass_mul
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.allowance
