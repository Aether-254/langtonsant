import RepriseApprox

/-!
# Positive density and nontranslation in the varying-observer language
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

open Cost Noisy Wheel

/-- Vanishing upper Banach mark density, in integer form. -/
def Thin (w : Nat → Bool) :=
  ∀ c, ∃ N, ∀ n≥N, ∀ t, c*marks (dropAt w t) n<n

variable {s : State} {w : Nat → Bool} {L : Nat}

theorem thin_limit (hs : FiniteSupport s.board) (hn : ¬PeriodicTail s)
    (hw : Limit s w) : Thin w := by
  intro c
  obtain ⟨N,he⟩ := all_sparse hs hn c
  refine ⟨N,fun n h t => ?_⟩
  obtain ⟨b,p,hp⟩ := drop_limit hw t n
  rw [←tally_reads hp]
  exact he _ h _ _

theorem physical_of_thick (hs : FiniteSupport s.board) (hw : Limit s w)
    (ht : ¬Thin w) : PeriodicTail s :=
  Classical.byContradiction (fun hn => ht (thin_limit hs hn hw))

theorem transient_or_thin (hs : FiniteSupport s.board) (hw : Limit s w) :
    Thin w ∨ ∃ b, Member s (dropAt w b) := by
  by_cases h : Thin w
  · exact .inl h
  obtain ⟨T,P,v,hp,hh⟩ := physical_of_thick hs hw h
  obtain ⟨b,hb,_⟩ := tail_member hh hp hw
  exact .inr ⟨b,hb⟩

theorem recurrent_or_thin (hs : FiniteSupport s.board) (hw : Limit s w)
    (hr : Recurrent w) : Thin w ∨ Member s w := by
  by_cases h : Thin w
  · exact .inl h
  obtain ⟨T,P,v,hp,hh⟩ := physical_of_thick hs hw h
  exact .inr ⟨hw,P,hp,recurrent_cycle hh hp hr hw⟩

theorem Dense.not_thin (h : Dense w L) (hp : 0<L) : ¬Thin w := by
  intro hg
  obtain ⟨N,he⟩ := hg (2*L)
  have hc := he (N+L) (by omega) 0
  have hz : dropAt w 0=w := funext (fun i => by simp [dropAt])
  rw [hz] at hc
  exact Nat.not_lt.mpr (h.lower hp (by omega)) hc

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.thin_limit
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.physical_of_thick
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.transient_or_thin
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.recurrent_or_thin
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Dense.not_thin
