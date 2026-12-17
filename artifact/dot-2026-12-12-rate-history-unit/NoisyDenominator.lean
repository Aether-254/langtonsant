import NoisyOriginal
import NoisyAttain

/-!
# The fixed denominator 104 for an arbitrary target period
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

variable {s : State} {v : Point} {w : Nat → Bool} {T q : Nat}

theorem standard_original (h : StandardHighwayFrom s T v) (hq : 0<q)
    (hw : Cycle w q) (a : Weights) (z : Box) (r : Nat) :
    (Budget s z a w q r ↔ optimum a q w≤104*r) ∧
    (Outer s z a w q r ↔ optimum a q w≤104*r) := by
  rw [←budget_scale (P:=104) (by decide),←outer_scale (P:=104) (by decide),Nat.mul_comm q 104]
  exact standard_target h hq hw a z _

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.standard_original
