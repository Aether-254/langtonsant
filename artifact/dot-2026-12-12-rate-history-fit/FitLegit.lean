import FitSolver

/-!
# Legitimate observers and a concrete list-state checker
-/
namespace LangtonsAnt.FinitePassage.Span.History.Fit

variable {s : State} {z p : Box} {off on : List Nat}

theorem head_clamp (s : State) (p : Box) (t : Nat) :
    bit s (fronts s p 0) t=bit s p t :=
  (coalesce (Grid.started s p 0) t (Nat.zero_le t)).2

theorem clamp_meets (s : State) (p : Box) (off on : List Nat) :
    Meets s (fronts s p 0) off on ↔ Meets s p off on := by
  simp only [Meets,head_clamp]

theorem legitimate (h : Grid.Least s z) :
    test s z off on=true ↔ ∃ p, Legit s p ∧ Meets s p off on := by
  rw [exact_fit]
  constructor
  · rintro ⟨p,hp,g⟩
    exact ⟨p,hp.legit h.legit,g⟩
  rintro ⟨p,hp,g⟩
  exact ⟨_,h.dominates hp,(clamp_meets _ _ _ _).mpr g⟩

theorem tightest (h : Grid.Least s z) (e : test s z off on=true) :
    Legit s (pad s z off) ∧ Meets s (pad s z off) off on ∧
    ∀ p, Legit s p → Meets s p off on → Covers (fronts s p 0) (pad s z off) := by
  obtain ⟨hp,hg,hm⟩ := least_solution e
  exact ⟨hp.legit h.legit,hg,
    fun p hp g => hm _ (h.dominates hp) ((clamp_meets _ _ _ _).mpr g)⟩

def check (f : FiniteState) (off on : List Nat) : Bool :=
  test f.toState (Grid.base f.pos f.black) off on

theorem check_iff {f : FiniteState} : check f off on=true ↔
    ∃ p, Legit f.toState p ∧ Meets f.toState p off on :=
  legitimate (Grid.least_finite f)

theorem check_false {f : FiniteState} : check f off on=false ↔
    let z := Grid.base f.pos f.black
    ∃ j ∈ on, bit f.toState z j=false ∨ ∃ i ∈ off, Clash f.toState z i j :=
  obstruction

end LangtonsAnt.FinitePassage.Span.History.Fit

#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.head_clamp
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.clamp_meets
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.legitimate
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.tightest
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.check_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.check_false
