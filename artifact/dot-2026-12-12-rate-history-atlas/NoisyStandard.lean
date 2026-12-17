import NoisyWindow

/-!
# Exact standard rates and uniform weighted lower bounds
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel Cost

variable {s : State} {v : Point} {w : Nat → Bool} {T q : Nat}

theorem standard_optimizer (h : StandardHighwayFrom s T v) (hq : 0<q)
    (hw : Cycle w (104*q)) (a : Weights) (z : Box) (r : Nat) :
    (Budget s z a w (104*q) r ↔ optimum a q w≤r) ∧
    (Outer s z a w (104*q) r ↔ optimum a q w≤r) := by
  have hu := (standard h).mpr (winner_spec a q w).1
  have hf := atlas_floor h a q w
  have he : optimum a q w=quote a (scalePoint v q) (104*q) w (winner a q w) :=
    (atlas_quote h hu a q w).symm
  rw [he] at hf ⊢
  exact optimizer (amplify h.1 q) (Nat.mul_pos (by decide) hq) hw hu hf z r

theorem standard_target (h : StandardHighwayFrom s T v) (hq : 0<q)
    (hw : Cycle w q) (a : Weights) (z : Box) (r : Nat) :
    (Budget s z a w (104*q) r ↔ optimum a q w≤r) ∧
    (Outer s z a w (104*q) r ↔ optimum a q w≤r) :=
  standard_optimizer h hq (target_mul hw 104) a z r

theorem standard_allowance (h : StandardHighwayFrom s T v) (z : Box) :
    ∃ H, ∀ q a w, Cycle w (104*q) → ∀ M t, H≤t+104*q*M → ∀ k p,
      k*optimum a q w≤price a s z p w t (104*q*k)+(M+2)*optimum a q w := by
  obtain ⟨H,he⟩ := allowance h.1 (by decide) z
  exact ⟨H,fun q a w hw => he q a w _ hw (atlas_floor h a q w)⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.standard_optimizer
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.standard_target
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.standard_allowance
