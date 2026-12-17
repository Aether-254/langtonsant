import NoisyRound

/-!
# Exact invariance under changing the block unit
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

variable {s : State} {z : Box} {w : Nat → Bool} {P q r : Nat} {a : Weights}

theorem budget_scale (h : 0<P) :
    Budget s z a w (q*P) (P*r) ↔ Budget s z a w q r := by
  constructor
  · rintro ⟨K,he⟩
    refine ⟨K+P*r,fun k => ?_⟩
    obtain ⟨l,hk,hl⟩ := round_up h k
    obtain ⟨t,p,hp⟩ := he l
    exact ⟨t,p,trim hk hl hp⟩
  rintro ⟨K,he⟩
  refine ⟨K,fun k => ?_⟩
  obtain ⟨t,p,hp⟩ := he (P*k)
  exact ⟨t,p,expand hp⟩

theorem outer_scale (h : 0<P) :
    Outer s z a w (q*P) (P*r) ↔ Outer s z a w q r := by
  constructor
  · intro g A
    obtain ⟨t,ht,K,he⟩ := g A
    refine ⟨t,ht,K+P*r,fun k => ?_⟩
    obtain ⟨l,hk,hl⟩ := round_up h k
    obtain ⟨p,hp,hh⟩ := he l
    exact ⟨p,hp,trim hk hl hh⟩
  intro g A
  obtain ⟨t,ht,K,he⟩ := g A
  refine ⟨t,ht,K,fun k => ?_⟩
  obtain ⟨p,hp,hh⟩ := he (P*k)
  exact ⟨p,hp,expand hh⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.budget_scale
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.outer_scale
