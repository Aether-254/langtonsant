import RepriseUniform

/-!
# Recurring prefixes survive arbitrarily sparse Hamming errors
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

open Cost Noisy

variable {s : State} {w : Nat → Bool} {m L : Nat}

/-- Quantitative obstruction: any forbidden prefix that recurs in
every target L-window forces mismatch fraction ≥1/(2L) on n≥L. -/
theorem missed (hL : 0<L)
    (h : ∀ t, ∃ b≥t, b+m≤t+L ∧ ∀ i<m, w (b+i)=w i)
    (hn : ¬∃ T p, Reads s p T w m) (t : Nat) (p : Box)
    (n : Nat) (hl : L≤n) : n≤2*L*errors s p w t n := by
  apply Dense.lower (w:=fun i => w i != bit s p (t+i)) _ hL hl
  intro T
  obtain ⟨b,hb,he,hg⟩ := h T
  apply Classical.byContradiction
  intro hx
  refine hn ⟨t+b,p,fun i hi => ?_⟩
  apply Classical.byContradiction
  intro hc
  refine hx ⟨b+i-T,by omega,?_⟩
  dsimp only
  rw [show T+(b+i-T)=b+i by omega,hg i hi,←Nat.add_assoc]
  exact bne_iff_ne.mpr (Ne.symm hc)

theorem exact_limit (hu : Uniform w) (ha : Near s w) : Limit s w := by
  intro m
  obtain ⟨L,hL,h⟩ := hu m
  obtain ⟨n,hn,t,p,he⟩ := ha (2*L) L
  apply Classical.byContradiction
  intro hx
  exact Nat.not_lt.mpr (missed hL h hx t p n hn) he

theorem near_of_limit (hw : Limit s w) : Near s w := by
  intro c N
  obtain ⟨t,p,h⟩ := hw (N+1)
  refine ⟨N+1,by omega,t,p,?_⟩
  rw [match_errors h w]
  have hm : mismatch w w (N+1)=0 := by
    unfold mismatch marks
    rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
    simp
  rw [hm,Nat.mul_zero]
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.missed
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.exact_limit
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.near_of_limit
