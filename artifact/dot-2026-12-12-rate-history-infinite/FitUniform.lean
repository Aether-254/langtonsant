import FitBounded

/-!
# Uniform padding budgets commute with arbitrary prefix tests
-/
namespace LangtonsAnt.FinitePassage.Span.History.Fit

variable {s : State} {z p q : Box} {off on : Nat → Bool} {M : Nat}

theorem nested_gap (h₁ : Covers p q) (h₂ : Covers q z) :
    gap q z≤gap p z := by
  unfold Covers at h₁ h₂
  unfold gap apart
  omega

theorem budget_wall (h : gap p z≤M) (d : Direction) :
    wall p d≤ceiling z+M := by
  have hg := wall_ceiling z d
  suffices wall p d≤wall z d+M by omega
  unfold gap apart at h
  cases d <;> dsimp only [wall] <;> omega

theorem uniform :
    (∃ p, Covers p z ∧ gap p z≤M ∧ AllAt s p off on) ↔
    ∀ n, ∃ p, Covers p z ∧ gap p z≤M ∧ Meets s p (ask off n) (ask on n) := by
  constructor
  · rintro ⟨p,hp,hg,hh⟩ n
    exact ⟨p,hp,hg,hh.restrict n⟩
  intro h
  have hl : Local s z off on := by
    intro n
    obtain ⟨p,hp,_,hh⟩ := h n
    exact exact_fit.mpr ⟨p,hp,hh⟩
  have hb : Bounded s z off := by
    refine ⟨ceiling z+M,fun i hi he => ?_⟩
    obtain ⟨p,hp,hg,hh⟩ := h (i+1)
    have hu := hh.1 i (ask_mem.mpr ⟨by omega,hi⟩)
    exact Int.le_trans ((erase s hp i).mp hu he) (budget_wall hg _)
  obtain ⟨N,hN⟩ := bounded_iff.mp hb
  obtain ⟨p,hp,hg,hh⟩ := h N
  have h₁ := hN.realize hl
  have h₂ : Covers p (pad s z (ask off N)) := pad_iff.mpr ⟨hp,hh.1⟩
  exact ⟨_,h₁.1,Nat.le_trans (nested_gap h₂ h₁.1) hg,h₁.2.1⟩

end LangtonsAnt.FinitePassage.Span.History.Fit

#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.nested_gap
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.budget_wall
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.uniform
