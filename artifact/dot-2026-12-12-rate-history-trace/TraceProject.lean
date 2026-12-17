import TracePass

/-!
# One joint period suffices after parity activation
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit

variable {s : State} {p z : Box} {w : Nat → Bool} {T U P q : Nat}

theorem Locked.project (h : Locked s z U P) (hp : Covers p z) (ht : U≤T)
    (hw : Cycle w q) (hq : 0<q) (hr : Reads s p T w (2*q+q*P)) :
    Projection s z (T+2*q) w := by
  have hc : Cycle w (q*P) := fun i => hw.mul i P
  have hb : Cycle (fun i => bit s z (T+2*q+i)) (q*P) := by
    intro i
    dsimp only
    rw [←Nat.add_assoc,Nat.mul_comm q P,h.mul (by omega)]
  intro i
  have he := h.pass hp ht hw hq hr (Nat.mod_lt i (Nat.mul_pos hq h.positive))
  have hm : bit s z (T+2*q+i%(q*P))=bit s z (T+2*q+i) := hb.reduce i
  rw [hm,hc.reduce] at he
  exact ⟨fun e => ⟨(he.mp e).1,i,e,rfl⟩,fun ⟨e,v⟩ => he.mpr ⟨e,v.reduce hc⟩⟩

theorem Limit.anchor_project (h : Limit s w) (hh : PeriodicTail s)
    (hw : Cycle w q) (hq : 0<q) : LateProjection s (anchor s) w := by
  obtain ⟨U,P,g⟩ := lock hh (anchor s)
  intro A
  obtain ⟨T,p,hr⟩ := h (q*(A+U)+(2*q+q*P))
  have hg := Nat.le_mul_of_pos_left (A+U) hq
  obtain ⟨hp,he⟩ := (hr.advance hw).clamp
  exact ⟨_,by omega,g.project hp (by omega) hw hq he⟩

theorem LateProjection.change (h : LateProjection s p w) (z : Box) :
    LateProjection s z w := by
  obtain ⟨U,hu⟩ := eventually s p z
  intro A
  obtain ⟨T,ht,e⟩ := h (A+U)
  refine ⟨T,by omega,fun i => ?_⟩
  rw [←hu _ (by omega)]
  exact e i

/-- The zero target is obtained by discarding both parities, regardless
of the actual motion of the ant. -/
theorem zero_project (s : State) (z : Box) (h : ¬Nonempty w) :
    LateProjection s z w := by
  intro A
  refine ⟨A,Nat.le_refl A,fun i => ?_⟩
  constructor
  · intro e
    exact (h ⟨i,e⟩).elim
  rintro ⟨_,j,hj,_⟩
  exact (h ⟨j,hj⟩).elim

theorem Limit.project (h : Limit s w) (hs : FiniteSupport s.board)
    (hw : Cycle w q) (hq : 0<q) (z : Box) : LateProjection s z w := by
  by_cases ho : Nonempty w
  · exact (h.anchor_project (h.physical hs hw hq ho) hw hq).change z
  exact zero_project s z ho

end LangtonsAnt.FinitePassage.Span.History.TraceLimit

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Locked.project
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Limit.anchor_project
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.LateProjection.change
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.zero_project
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Limit.project
