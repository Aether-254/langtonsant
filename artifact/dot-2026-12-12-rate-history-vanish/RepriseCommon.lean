import RepriseFix

/-!
# Exact suffix restoration and the silent exception
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

open Cost Wheel

/-- The entire stream occurs, starting arbitrarily late, at *each*
fixed observer. The start may depend on that observer and lower bound. -/
def Everywhere (s : State) (w : Nat → Bool) :=
  ∀ y A, ∃ t≥A, Suffix s y t w

variable {s : State} {w : Nat → Bool} {z : Box}

theorem Everywhere.common (h : Everywhere s w) : Common s w := by
  obtain ⟨t,_,he⟩ := h (anchor s) 0
  exact ⟨anchor s,t,he⟩

theorem vanishing_iff (hs : FiniteSupport s.board) (hu : Uniform w) :
    Vanish s z w ↔ Everywhere s w ∨ (w=silent ∧ ¬PeriodicTail s) := by
  constructor
  · intro h
    obtain ⟨_,q,hq,hc⟩ := (member_iff hs).mpr ⟨hu,h.near⟩
    have hf := (fixed_iff hu).mp h
    rcases (affordable_iff hs hc hq z).mp hf.affordable with g|g
    · exact .inl (fun y => g.late hc hq y)
    exact .inr g
  rintro (h|⟨rfl,hh⟩)
  · exact vanish_of_common h.common z
  exact (fixed_iff hu).mpr (quiet hs hh z)

theorem marked_iff (hs : FiniteSupport s.board) (hu : Uniform w) (ho : Nonempty w) :
    Vanish s z w ↔ Everywhere s w := by
  rw [vanishing_iff hs hu]
  have hn : w≠silent := by
    obtain ⟨i,hi⟩ := ho
    intro h;rw [h] at hi;contradiction
  simp [hn]

theorem common_iff (hs : FiniteSupport s.board) (hu : Uniform w) (ho : Nonempty w) :
    Vanish s z w ↔ Common s w :=
  ⟨fun h => ((marked_iff hs hu ho).mp h).common,fun hc => vanish_of_common hc z⟩

theorem physical_iff (hh : PeriodicTail s) (hu : Uniform w) :
    Vanish s z w ↔ Everywhere s w := by
  constructor
  · intro h
    have hm := (member_translating hh).mpr ⟨hu,h.near⟩
    obtain ⟨T,P,v,hp,hg⟩ := hh
    have hc := (bounded_iff hg hp hm z).mp ((fixed_iff hu).mp h).affordable
    exact fun y => hc.late (physical_period hg hp hm) hp y
  exact fun h => vanish_of_common h.common z

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Everywhere.common
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.vanishing_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.marked_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.common_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.physical_iff
