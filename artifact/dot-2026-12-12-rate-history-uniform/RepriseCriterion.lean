import RepriseThin

/-!
# Every uniformly recurrent Hamming approximation is periodic and exact
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

open Wheel Noisy

variable {s : State} {w : Nat → Bool}

theorem physical (hs : FiniteSupport s.board) (hu : Uniform w)
    (ha : Near s w) (ho : Nonempty w) : PeriodicTail s := by
  obtain ⟨L,hL,h⟩ := hu.dense ho
  exact physical_of_thick hs (exact_limit hu ha) (h.not_thin hL)

/-- No period is supplied or assumed of the target. -/
theorem member_iff (hs : FiniteSupport s.board) :
    Member s w ↔ Uniform w ∧ Near s w := by
  constructor
  · rintro ⟨hw,q,hq,hc⟩
    exact ⟨uniform_of_cycle hc hq,near_of_limit hw⟩
  rintro ⟨hu,ha⟩
  have hw := exact_limit hu ha
  refine ⟨hw,?_⟩
  by_cases ho : Nonempty w
  · obtain ⟨T,P,v,hp,hh⟩ := physical hs hu ha ho
    exact ⟨P,hp,recurrent_cycle hh hp hu.recurrent hw⟩
  have hz (i : Nat) : w i=false := Bool.eq_false_iff.mpr (fun h => ho ⟨i,h⟩)
  exact ⟨1,by decide,fun i => (hz _).trans (hz i).symm⟩

theorem member_translating (hh : PeriodicTail s) :
    Member s w ↔ Uniform w ∧ Near s w := by
  constructor
  · rintro ⟨hw,q,hq,hc⟩
    exact ⟨uniform_of_cycle hc hq,near_of_limit hw⟩
  rintro ⟨hu,ha⟩
  obtain ⟨T,P,v,hp,h⟩ := hh
  have hw := exact_limit hu ha
  exact ⟨hw,P,hp,recurrent_cycle h hp hu.recurrent hw⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.physical
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.member_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.member_translating
