import TraceAxial

/-!
# Exactly when a varying-observer periodic limit is a genuine suffix
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit

/-- A single finite observer producing all bits, at one aligned start. -/
def Common (s : State) (w : Nat → Bool) := ∃ p T, Suffix s p T w

variable {s : State} {p z : Box} {v : Point} {w : Nat → Bool} {T P q : Nat}

theorem Common.nonzero (h : Common s w) : Nonempty w := by
  obtain ⟨z,t,hz⟩ := h
  obtain ⟨i,hi,he⟩ := later_record s z.a z.b z.c z.d t
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  exact ⟨j,(hz j).symm.trans he⟩

theorem Common.late (h : Common s w) (hw : Cycle w q) (hq : 0<q) (z : Box) :
    ∀ A, ∃ t≥A, Suffix s z t w := by
  obtain ⟨p,T,hp⟩ := h
  obtain ⟨U,hu⟩ := eventually s z p
  intro A
  have hg := Nat.le_mul_of_pos_left (A+U) hq
  refine ⟨T+q*(A+U),by omega,fun i => ?_⟩
  rw [hu _ (by omega),Nat.add_assoc,hp,hw.lift]

theorem Limit.axial (h : Limit s w) (hw : Cycle w q) (hq : 0<q)
    (ho : Nonempty w) (hh : HighwayFrom s T P v) (hp : 0<P)
    (hv : v.1=0 ∨ v.2=0) (z : Box) :
    ∀ A, ∃ t≥A, Suffix s z t w ∧ Moving s v t w :=
  ((h.anchor_project ⟨T,P,v,hp,hh⟩ hw hq).change z).axial_suffix ho hh hp hv

theorem common_iff (hh : HighwayFrom s T P v) (hp : 0<P)
    (hw : Cycle w q) (hq : 0<q) :
    Common s w ↔ Limit s w ∧ Nonempty w ∧ (Mixed w ∨ v.1=0 ∨ v.2=0) := by
  constructor
  · intro h
    have ho := h.nonzero
    obtain ⟨p,t,he⟩ := h
    refine ⟨he.limit,ho,?_⟩
    by_cases hx : v.1=0
    · exact .inr (.inl hx)
    by_cases hy : v.2=0
    · exact .inr (.inr hy)
    exact .inl (he.both hh hx hy)
  rintro ⟨h,ho,hm|hv⟩
  · obtain ⟨t,_,he⟩ := h.anchor_project ⟨T,P,v,hp,hh⟩ hw hq 0
    exact ⟨_,_,he.full hm⟩
  obtain ⟨t,_,he,_⟩ := h.axial hw hq ho hh hp hv (anchor s) 0
  exact ⟨_,_,he⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Common.nonzero
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Common.late
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Limit.axial
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.common_iff
