import FocusFull

/-!
# Opposite parities distinguish the full family from either projection
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus

/-- A pair of observed marks of opposite relative time parity. -/
def Cross (w : Nat → Bool) :=
  ∃ i<100, ∃ j<100, w i=true ∧ w j=true ∧ i%2≠j%2

variable {u v w : Nat → Bool} {j : Nat}

theorem full_cross (hj : j<104) : Cross (view pulse .full j) := by
  have he : Twin (view pulse .even j) := ⟨_,_,even_two hj⟩
  have ho : Twin (view pulse .odd j) := ⟨_,_,odd_two hj⟩
  obtain ⟨a,ha,ea⟩ := he.visible
  obtain ⟨b,hb,eb⟩ := ho.visible
  change slice pulse 0 (j+a)=true at ea
  change slice pulse 1 (j+b)=true at eb
  simp only [slice,Bool.and_eq_true,decide_eq_true_eq] at ea eb
  exact ⟨a,ha,b,hb,ea.1,eb.1,by omega⟩

theorem Cross.transfer (hu : Cross u) (h : Same u v 100) : Cross v := by
  obtain ⟨a,ha,b,hb,ea,eb,he⟩ := hu
  exact ⟨a,ha,b,hb,(h _ ha).symm.trans ea,(h _ hb).symm.trans eb,he⟩

theorem no_cross (ht : Twin w) : ¬Cross w := by
  rintro ⟨a,ha,b,hb,ea,eb,he⟩
  exact he (ht.same_parity (by omega) (by omega) ea eb)

theorem silent_plain : ¬Cross silent := by
  rintro ⟨a,_,b,_,ea,_⟩;contradiction

theorem silent_twin (ht : Twin w) : ¬Same w silent 100 := by
  intro h
  obtain ⟨i,hi,he⟩ := ht.visible
  rw [h _ hi] at he
  contradiction

theorem classify (hw : w ∈ atlas) :
    w=silent ∨ Twin w ∨ ∃ j<104, w=view pulse .full j := by
  rcases in_catalogue.mp hw with e|⟨m,j,hj,rfl⟩
  · exact .inl e
  cases m
  · exact .inr (.inr ⟨_,hj,rfl⟩)
  · exact .inr (.inl ⟨_,_,even_two hj⟩)
  exact .inr (.inl ⟨_,_,odd_two hj⟩)

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.full_cross
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.Cross.transfer
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.no_cross
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.silent_plain
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.silent_twin
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.classify
