import PassageAdvance

/-!
# Exact eventual frequency of new coordinate extremes

Under any translation of the physical trajectory, the Boolean event
indicator itself is eventually periodic, and the count over each period
is the L¹ displacement. The stated period need not be primitive.
-/
namespace LangtonsAnt.FinitePassage.Span

theorem event_schedule {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (a b c d : Int) :
    ∃ U≥T+P, (∀ t≥U, record s a b c d (t+P)=record s a b c d t) ∧
      ∀ t≥U, ∀ k : Nat, (events s a b c d t (P*k)).length=k*(v.1.natAbs+v.2.natAbs) := by
  obtain ⟨U,hu,he⟩ := extent_transport h a b c d
  refine ⟨U,hu,?_,?_⟩
  · intro t ht
    have h₁ := he t ht
    have h₂ := he (t+1) (by omega)
    rw [show t+1+P=t+P+1 by omega,extent_step,extent_step] at h₂
    cases hx : record s a b c d t <;> cases hy : record s a b c d (t+P) <;>
      simp [hx,hy] at h₂ <;> first | rfl | omega
  · intro t ht k
    have hm : extent s a b c d (t+P*k)=extent s a b c d t+
        k*(v.1.natAbs+v.2.natAbs) := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,he _ (by omega),ih,Nat.succ_mul];omega
    rw [event_change] at hm
    exact Nat.add_left_cancel hm

theorem not_sparse {s : State} (h : PeriodicTail s) (a b c d : Int) :
    ¬Sparse s a b c d := by
  intro hs
  obtain ⟨T,P,v,hp,hh⟩ := h
  obtain ⟨U,_,_,hw⟩ := event_schedule hh a b c d
  obtain ⟨L,hl⟩ := hs P
  have he := hl U (P*L) (Nat.le_mul_of_pos_left L hp)
  rw [hw U (Nat.le_refl _) L] at he
  have hv : 0<v.1.natAbs+v.2.natAbs := by
    have hne := hh.drift_ne_zero hp
    obtain ⟨x,y⟩ := v
    simp only [ne_eq,Prod.mk.injEq] at hne
    omega
  exact Nat.not_le.mpr he (Nat.mul_le_mul_left P (Nat.le_mul_of_pos_right _ hv))

/-- An exact characterization using only the record indicator. -/
theorem sparse_iff {s : State} {a b c d : Int} (h : InkRectangle s a b c d) :
    Sparse s a b c d ↔ ¬PeriodicTail s :=
  ⟨fun hs hp => not_sparse hp a b c d hs,sparse h⟩

theorem witness_or_sparse {s : State} {a b c d : Int} (h : InkRectangle s a b c d) :
    Sparse s a b c d ∨
    ∃ T P : Nat, ∃ v : Point, 0<P ∧ v≠(0,0) ∧ HighwayFrom s T P v ∧
      ∃ U≥T+P, (∀ t≥U, record s a b c d (t+P)=record s a b c d t) ∧
        ∀ t≥U, ∀ k : Nat, (events s a b c d t (P*k)).length=k*(v.1.natAbs+v.2.natAbs) := by
  by_cases hp : PeriodicTail s
  · obtain ⟨T,P,v,hP,hh⟩ := hp
    exact Or.inr ⟨T,P,v,hP,hh.drift_ne_zero hP,hh,event_schedule hh a b c d⟩
  exact Or.inl (sparse h hp)

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.event_schedule
#print axioms LangtonsAnt.FinitePassage.Span.not_sparse
#print axioms LangtonsAnt.FinitePassage.Span.sparse_iff
#print axioms LangtonsAnt.FinitePassage.Span.witness_or_sparse
