import CostCharge

/-!
# Sharp standard-window budgets, including the silent limit
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

open Wheel

variable {s : State} {w : Nat → Bool} {T : Nat} {v : Point}

theorem standard_lower (h : StandardHighwayFrom s T v) (hw : w ∈ atlas) (z : Box) :
    ∃ U, ∀ k t p, Reads s p t w (104*k) → k*fee w≤gap p z+U := by
  obtain ⟨U,hu⟩ := lower h.1 (by decide) ((standard h).mpr hw) z
  refine ⟨U,fun k t p he => ?_⟩
  have hp := hu k t p he
  rw [standard_mass h] at hp
  rw [fee,Nat.mul_sub]
  omega

theorem standard_price (h : StandardHighwayFrom s T v) (hw : w ∈ atlas)
    (z : Box) (A : Nat) :
    ∃ t≥A, ∀ k, ∃ p, Covers p z ∧ Reads s p t w (104*k) ∧
      gap p z=k*fee w+gap (fronts s z t) z := by
  have hp := exact_price h.1 (by decide) ((standard h).mpr hw) z A
  rw [standard_mass h] at hp
  exact hp

theorem standard_rate (h : StandardHighwayFrom s T v) (hw : w ∈ atlas)
    (z : Box) (r : Nat) :
    (Rate s z w 104 r ↔ fee w≤r) ∧ (OuterRate s z w 104 r ↔ fee w≤r) := by
  have g := (standard h).mpr hw
  rw [sharp h.1 (by decide) g,sharp_outer h.1 (by decide) g,standard_mass h]
  exact ⟨Iff.rfl,Iff.rfl⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.standard_lower
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.standard_price
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost.standard_rate
