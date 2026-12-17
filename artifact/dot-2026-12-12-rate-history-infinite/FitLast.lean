import FitStream

/-!
# Exactly the eventually vacuous zero constraints
-/
namespace LangtonsAnt.FinitePassage.Span.History.Fit

/-- The zero requests are allowed to continue forever. Only those
that suppress a baseline record need to be exhausted by N. -/
def Spent (s : State) (z : Box) (off : Nat → Bool) (N : Nat) : Prop :=
  ∀ i≥N, off i=true → bit s z i=false

variable {s : State} {z p : Box} {off on : Nat → Bool} {N : Nat}

theorem finite_pressure (z : Box) (he : ∀ i, off i=true → bit s p i=false) :
    ∃ N, Spent s z off N := by
  obtain ⟨N,hs⟩ := eventually s p z
  refine ⟨N,fun i hi g => ?_⟩
  rw [←hs i hi,he i g]

theorem Spent.zeroes (h : Spent s z off N) :
    Covers p (pad s z (ask off N)) ↔
      Covers p z ∧ ∀ i, off i=true → bit s p i=false := by
  rw [pad_iff]
  constructor
  · rintro ⟨hp,hh⟩
    refine ⟨hp,fun i hi => ?_⟩
    by_cases g : i<N
    · exact hh i (ask_mem.mpr ⟨g,hi⟩)
    exact untouched hp (h i (by omega) hi)
  rintro ⟨hp,hh⟩
  exact ⟨hp,fun i hi => hh i (ask_mem.mp hi).2⟩

theorem Spent.realize (h : Spent s z off N) (g : Local s z off on) :
    let p := pad s z (ask off N)
    Covers p z ∧ AllAt s p off on ∧
      ∀ q, Covers q z → AllAt s q off on → Covers q p := by
  have hp := h.zeroes.mp (Grid.covers_self _)
  refine ⟨hp.1,⟨hp.2,?_⟩,fun q hq hh => h.zeroes.mpr ⟨hq,hh.1⟩⟩
  intro j hj
  obtain ⟨hb,he⟩ := local_iff.mp g j hj
  exact (pad_mark _ _ _ _).mpr ⟨hb,fun i hi => he i (ask_mem.mp hi).2⟩

theorem Spent.fixed (h : Spent s z off N) {M : Nat} (g : N≤M) :
    pad s z (ask off M)=pad s z (ask off N) := by
  have h₁ : Spent s z off M := fun i hi => h i (Nat.le_trans g hi)
  apply Grid.covers_eq
  · exact h.zeroes.mpr (h₁.zeroes.mp (Grid.covers_self _))
  exact h₁.zeroes.mpr (h.zeroes.mp (Grid.covers_self _))

end LangtonsAnt.FinitePassage.Span.History.Fit

#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.finite_pressure
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.Spent.zeroes
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.Spent.realize
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.Spent.fixed
