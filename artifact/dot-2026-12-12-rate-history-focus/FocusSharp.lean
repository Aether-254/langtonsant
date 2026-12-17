import FocusPrefix

/-!
# The obstruction at 99: one shared visible mark at offset 89
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus

def left := view pulse .even 5
def right := view pulse .odd 52

theorem collision :
    left ∈ atlas ∧ right ∈ atlas ∧
    (∀ i<99, (left i=true ↔ i=89) ∧ (right i=true ↔ i=89)) ∧
    left 99=false ∧ right 99=true := by
  refine ⟨in_catalogue.mpr (.inr ⟨.even,5,by decide,rfl⟩),
    in_catalogue.mpr (.inr ⟨.odd,52,by decide,rfl⟩),?_,?_,?_⟩
  · intro i hi
    rw [left,right,even_marks,odd_marks]
    omega
  · rw [←Bool.not_eq_true,left,even_marks]
    omega
  rw [right,odd_marks]
  omega

theorem last_ambiguity : left≠right ∧ Same left right 99 := by
  obtain ⟨_,_,h,hl,hr⟩ := collision
  constructor
  · intro he
    rw [he,hr] at hl;contradiction
  intro i hi
  rw [Bool.eq_iff_iff,(h i hi).1,(h i hi).2]

theorem sharp (n : Nat) :
    (∀ u ∈ atlas, ∀ v ∈ atlas, Same u v n → u=v) ↔ 100≤n := by
  constructor
  · intro h
    by_cases he : 100≤n
    · exact he
    have g := h _ collision.1 _ collision.2.1
      (fun i hi => last_ambiguity.2 i (by omega))
    exact (last_ambiguity.1 g).elim
  exact fun he _ hu _ hv => enough he hu hv

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.collision
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.last_ambiguity
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.sharp
