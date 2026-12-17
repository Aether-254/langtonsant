import LocalityRatio

/-!
# An explicit robust gap for any recurrence modulus or period bound
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

open Noisy Wheel

variable {s : State} {v : Point} {T : Nat}

theorem robust (hh : StandardHighwayFrom s T v) :
    ∃ H, ∀ w L, Fault w L →
      (∀ t≥H, ∀ k p, k≤errors s p w t (L*k)+2) ∧
      ∀ t p n, n<(H-t)+L*(errors s p w t n+3) := by
  obtain ⟨H,P,hl⟩ := lock ⟨T,104,v,by decide,hh.1⟩ (anchor s)
  refine ⟨H,fun w L hf => ⟨?_,length_bound hh hl hf⟩⟩
  intro t ht k p
  simpa only [Nat.zero_add] using bill hh hl hf (t:=t) (b:=0) ht p k

theorem return_gap (hh : StandardHighwayFrom s T v) :
    ∃ H, ∀ w L, Return101 w L → w∉atlas →
      (∀ t≥H, ∀ k p, k≤errors s p w t (L*k)+2) ∧
      ∀ t p n, n<(H-t)+L*(errors s p w t n+3) := by
  obtain ⟨H,he⟩ := robust hh
  exact ⟨H,fun w L hr hw => he w L (fault_of_return hr hw)⟩

theorem period_gap (hh : StandardHighwayFrom s T v) :
    ∃ H, ∀ w q, 0<q → Cycle w q → w∉atlas →
      (∀ t≥H, ∀ k p, k≤errors s p w t ((q+100)*k)+2) ∧
      ∀ t p n, n<(H-t)+(q+100)*(errors s p w t n+3) := by
  obtain ⟨H,he⟩ := return_gap hh
  exact ⟨H,fun w q hp hw => he w _ (return_cycle hw hp)⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.robust
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.return_gap
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.period_gap
