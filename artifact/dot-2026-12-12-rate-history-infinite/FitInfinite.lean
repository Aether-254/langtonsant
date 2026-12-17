import FitLast

/-!
# Exact infinite criterion with a single observer
-/
namespace LangtonsAnt.FinitePassage.Span.History.Fit

variable {s : State} {z p : Box} {off on : Nat → Bool}

theorem global_iff : Global s z off on ↔ Local s z off on ∧ ∃ N, Spent s z off N := by
  constructor
  · intro h
    refine ⟨h.local,?_⟩
    obtain ⟨p,_,hp⟩ := h
    exact finite_pressure z hp.1
  rintro ⟨hg,N,h⟩
  have hh := h.realize hg
  exact ⟨_,hh.1,hh.2.1⟩

theorem global_legit (h : Grid.Least s z) :
    Global s z off on ↔ ∃ p, Legit s p ∧ AllAt s p off on := by
  constructor
  · rintro ⟨p,hp,g⟩
    exact ⟨p,hp.legit h.legit,g⟩
  rintro ⟨p,hp,hg⟩
  refine ⟨_,h.dominates hp,?_⟩
  simpa only [AllAt,head_clamp] using hg

theorem all_checked (f : FiniteState) (off on : Nat → Bool) :
    (∃ p, Legit f.toState p ∧ AllAt f.toState p off on) ↔
      (∀ n, check f (ask off n) (ask on n)=true) ∧
      ∃ N, Spent f.toState (Grid.base f.pos f.black) off N := by
  rw [←global_legit (Grid.least_finite f),global_iff]
  rfl

end LangtonsAnt.FinitePassage.Span.History.Fit

#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.global_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.global_legit
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.all_checked
