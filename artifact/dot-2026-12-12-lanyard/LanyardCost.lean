import LanyardPair
import RiggingRate

/-!
# From local pair and triple rules to the exact tariff

The remaining hypotheses are the TOPSAIL pair classification
and BOWLINE's exclusion of (10,44). No assumption about the
status of (10,42) is required.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

open Inlet Tack Palette
variable {f : FiniteState} {r : Direction} {p o q : Point} {x : Nat → Point}
  {t u v : Nat}

theorem prices (a : Topsail.Costs f) (b : Rigging.No44 f) : Prices f where
  low := low
  pair := exact_pair
  cover := by
    intro r t u v o p q z l w
    rcases a z l w with h|⟨g,k⟩|e
    · exact .inl h
    · exact False.elim (b z g w k)
    exact .inr e

#print axioms prices
end LangtonsAnt.Pigment.Lanyard
