import TraceLimit

/-!
# Recovery of the complete ordered target for mixed and odd periods
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit

/-- Exact, with one fixed observer and all digits in the specified phase. -/
def Suffix (s : State) (p : Box) (T : Nat) (w : Nat → Bool) : Prop :=
  ∀ i, bit s p (T+i)=w i

variable {s : State} {z p : Box} {w : Nat → Bool} {T q : Nat}

theorem Suffix.limit (h : Suffix s p T w) : Limit s w :=
  fun _ => ⟨T,p,fun i _ => h i⟩

theorem Projection.full (h : Projection s z T w) (hm : Mixed w) : Suffix s z T w := by
  intro i
  rw [Bool.eq_iff_iff,h i]
  exact ⟨fun g => ⟨g,hm i⟩,fun g => g.1⟩

theorem mixed_iff (hs : FiniteSupport s.board) (hw : Cycle w q) (hq : 0<q)
    (hm : Mixed w) (z : Box) :
    Limit s w ↔ ∀ A, ∃ T≥A, Suffix s z T w := by
  constructor
  · intro h A
    obtain ⟨T,ht,hg⟩ := h.project hs hw hq z A
    exact ⟨T,ht,hg.full hm⟩
  intro h
  obtain ⟨T,_,he⟩ := h 0
  exact he.limit

theorem odd_iff (hs : FiniteSupport s.board) (hw : Cycle w q)
    (ho : q%2≠0) (h : Nonempty w) (z : Box) :
    Limit s w ↔ ∀ A, ∃ T≥A, Suffix s z T w :=
  mixed_iff hs hw (by omega) (hw.odd ho h) z

end LangtonsAnt.FinitePassage.Span.History.TraceLimit

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Suffix.limit
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Projection.full
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.mixed_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.odd_iff
