import TraceRealize

/-!
# Exact periodic closure under varying starts and observers
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit

variable {s : State} {z : Box} {w : Nat → Bool} {q : Nat}

theorem limit_iff (hs : FiniteSupport s.board) (hw : Cycle w q) (hq : 0<q)
    (z : Box) : Limit s w ↔ LateProjection s z w :=
  ⟨fun h => h.project hs hw hq z,fun g => g.beyond.limit⟩

theorem some_projection (hs : FiniteSupport s.board) (hw : Cycle w q) (hq : 0<q)
    (z : Box) : Limit s w ↔ ∃ T, Projection s z T w := by
  constructor
  · intro h
    obtain ⟨T,_,e⟩ := h.project hs hw hq z 0
    exact ⟨T,e⟩
  rintro ⟨T,h⟩
  exact h.limit

theorem beyond_iff (hs : FiniteSupport s.board) (hw : Cycle w q) (hq : 0<q)
    (z : Box) : Limit s w ↔ Beyond s z w :=
  ⟨fun h => (h.project hs hw hq z).beyond,fun g => g.limit⟩

theorem legal_iff (hs : FiniteSupport s.board) (hw : Cycle w q) (hq : 0<q) :
    Limit s w ↔ Legal s w := by
  obtain ⟨z,hz⟩ := (Grid.least_iff s).mpr hs
  exact ⟨fun h => ((beyond_iff hs hw hq z).mp h).legal hz.legit,fun g => g.limit⟩

theorem zero_limit (s : State) : Limit s (fun _ => false) := by
  have h : ¬Nonempty (fun _ => false) := by rintro ⟨_,h⟩;contradiction
  exact (zero_project s (anchor s) h).beyond.limit

theorem zero_exception (s : State) :
    Limit s (fun _ => false) ∧ ¬∃ p T, ∀ i, bit s p (T+i)=false := by
  refine ⟨zero_limit s,?_⟩
  rintro ⟨p,T,h⟩
  obtain ⟨t,ht,he⟩ := later_record s p.a p.b p.c p.d T
  have g := h (t-T)
  rw [Nat.add_sub_of_le ht] at g
  exact Bool.false_ne_true (g.symm.trans he)

end LangtonsAnt.FinitePassage.Span.History.TraceLimit

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.limit_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.some_projection
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.beyond_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.legal_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.zero_limit
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.zero_exception
