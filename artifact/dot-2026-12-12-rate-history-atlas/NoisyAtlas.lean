import NoisyJoint
import CostCharge

/-!
# A 313-candidate optimizer independent of drift orientation
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel Cost

/-- q counts physical 104-step blocks in one joint comparison panel.
A q-periodic target is allowed, as is any target of period 104q. -/
def score (a : Weights) (q : Nat) (w u : Nat → Bool) :=
  a.pad*(q*fee u)+a.err*mismatch w u (104*q)

/-- No input from the trajectory. Only the target, multiplier and weights. -/
def winner (a : Weights) (q : Nat) (w : Nat → Bool) := choose (score a q w) atlas

def optimum (a : Weights) (q : Nat) (w : Nat → Bool) := score a q w (winner a q w)

variable {s : State} {v : Point} {w u : Nat → Bool} {T q : Nat}

theorem atlas_quote (h : StandardHighwayFrom s T v) (hu : Member s u)
    (a : Weights) (q : Nat) (w : Nat → Bool) :
    quote a (scalePoint v q) (104*q) w u=score a q w u := by
  rw [quote_mul (physical_period h.1 (by decide) hu),standard_mass h]
  rfl

theorem winner_spec (a : Weights) (q : Nat) (w : Nat → Bool) :
    winner a q w ∈ atlas ∧ ∀ u ∈ atlas, optimum a q w≤score a q w u := by
  obtain ⟨hu,he⟩ := choose_spec (fun _ => standard blank_standard) (score a q w)
  exact ⟨(standard blank_standard).mp hu,fun u h => he u ((standard blank_standard).mpr h)⟩

theorem atlas_floor (h : StandardHighwayFrom s T v) (a : Weights)
    (q : Nat) (w : Nat → Bool) :
    Floor s a (scalePoint v q) (104*q) w (optimum a q w) := by
  intro u hu
  rw [atlas_quote h hu]
  exact (winner_spec a q w).2 u ((standard h).mp hu)

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.atlas_quote
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.winner_spec
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.atlas_floor
