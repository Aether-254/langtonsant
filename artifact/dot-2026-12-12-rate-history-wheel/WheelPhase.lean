import WheelMode

/-!
# Recovering a mode and a reduced phase from any nonzero periodic limit
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

/-- The family ranges over infinite streams having some positive period;
the supplied period is not part of a stream's identity. -/
def Member (s : State) (w : Nat → Bool) : Prop :=
  Limit s w ∧ ∃ q, 0<q ∧ Cycle w q

variable {s : State} {p z : Box} {w f : Nat → Bool} {T P : Nat}

theorem late_phase (h : Suffix s p T f) (hc : Cycle f P) {t : Nat} (ht : T≤t) :
    Suffix s p t (view f .full ((t-T)%P)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  intro i
  rw [Nat.add_assoc,h,Nat.add_sub_cancel_left,view,layer]
  rw [←hc.mul (d%P+i) (d/P)]
  have := Nat.mod_add_div d P
  rw [show d%P+i+P*(d/P)=d+i by omega]

theorem find_name (hh : PeriodicTail s) (hg : Common s f)
    (hc : Cycle f P) (hp : 0<P) (hw : Member s w) (ho : Nonempty w) :
    ∃ m j, j<P ∧ w=view f m j := by
  obtain ⟨p,T,h⟩ := hg
  obtain ⟨hl,q,hq,he⟩ := hw
  obtain ⟨t,ht,g⟩ := (hl.anchor_project hh he hq).change p T
  obtain ⟨m,hm⟩ := named g (late_phase h hc ht) ho
  exact ⟨m,_,Nat.mod_lt _ hp,hm⟩

theorem full_suffix (h : Suffix s p T f) (j : Nat) :
    Suffix s p (T+j) (view f .full j) := by
  intro i
  rw [Nat.add_assoc,h]
  rfl

theorem full_common (h : Common s f) (j : Nat) : Common s (view f .full j) := by
  obtain ⟨p,T,g⟩ := h
  exact ⟨_,_,full_suffix g j⟩

theorem view_limit (h : Common s f) (m : Mode) (j : Nat) : Limit s (view f m j) := by
  obtain ⟨p,T,hf⟩ := h
  have hg := full_suffix hf j
  cases m
  · exact hg.limit
  · change Limit s (view f (parity 0) j)
    rw [view_slice]
    exact (hg.slice_project _).limit
  change Limit s (view f (parity 1) j)
  rw [view_slice]
  exact (hg.slice_project _).limit

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.late_phase
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.find_name
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.full_suffix
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.full_common
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.view_limit
