import FitPair

/-!
# A direct finite partial-record solver with singleton and pair obstructions
-/
namespace LangtonsAnt.FinitePassage.Span.History.Fit

/-- First pad out the zero constraints, then check every requested one. -/
def test (s : State) (z : Box) (off on : List Nat) : Bool :=
  on.all (bit s (pad s z off))

variable {s : State} {z p : Box} {off on : List Nat}

theorem test_pad : test s z off on=true ↔ Meets s (pad s z off) off on := by
  rw [test,List.all_eq_true]
  exact ⟨fun h => ⟨(padded _ _ _).2,h⟩,fun h => h.2⟩

theorem exact_fit : test s z off on=true ↔
    ∃ p, Covers p z ∧ Meets s p off on := by
  rw [test_pad]
  constructor
  · intro h;exact ⟨_,(padded _ _ _).1,h⟩
  rintro ⟨p,hp,ho,hj⟩
  have hg : Covers p (pad s z off) := pad_iff.mpr ⟨hp,ho⟩
  exact ⟨(padded _ _ _).2,fun j h => ((keep s hg j).mp (hj j h)).1⟩

theorem criterion : test s z off on=true ↔
    ∀ j ∈ on, bit s z j=true ∧ ∀ i ∈ off, ¬Clash s z i j := by
  simp only [test,List.all_eq_true,pad_mark]

theorem obstruction : test s z off on=false ↔
    ∃ j ∈ on, bit s z j=false ∨ ∃ i ∈ off, Clash s z i j := by
  rw [←Bool.not_eq_true,criterion]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hg
    apply h
    intro j hj
    refine ⟨?_,fun i hi g => hg ⟨j,hj,.inr ⟨i,hi,g⟩⟩⟩
    cases e : bit s z j
    · exact False.elim (hg ⟨j,hj,.inl e⟩)
    rfl
  rintro ⟨j,hj,he⟩ h
  rcases he with e|⟨i,hi,e⟩
  · have := (h j hj).1
    rw [e] at this
    contradiction
  exact (h j hj).2 i hi e

theorem least_solution (h : test s z off on=true) :
    Covers (pad s z off) z ∧ Meets s (pad s z off) off on ∧
    ∀ p, Covers p z → Meets s p off on → Covers p (pad s z off) :=
  ⟨(padded _ _ _).1,test_pad.mp h,fun _ hp g => pad_iff.mpr ⟨hp,g.1⟩⟩

end LangtonsAnt.FinitePassage.Span.History.Fit

#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.test_pad
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.exact_fit
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.criterion
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.obstruction
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.least_solution
