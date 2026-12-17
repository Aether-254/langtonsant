import NoisyScale

/-!
# Thresholds in the original target unit for arbitrary translations
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel Cost

variable {s : State} {v : Point} {w : Nat → Bool} {T P q : Nat}

theorem original (hh : HighwayFrom s T P v) (hp : 0<P) (hq : 0<q)
    (hw : Cycle w q) (a : Weights) (z : Box) (r : Nat) :
    let good := ∃ u, Member s u ∧
      a.pad*(q*(mass v-marks u P))+a.err*mismatch w u (P*q)≤P*r
    (Budget s z a w q r ↔ good) ∧ (Outer s z a w q r ↔ good) := by
  have he : (∃ u, Member s u ∧ quote a (scalePoint v q) (P*q) w u≤P*r) ↔
      ∃ u, Member s u ∧ a.pad*(q*(mass v-marks u P))+a.err*mismatch w u (P*q)≤P*r := by
    apply exists_congr
    intro u
    apply and_congr_right
    intro hu
    rw [quote_mul (physical_period hh hp hu)]
  dsimp only
  rw [←budget_scale hp,←outer_scale hp,Nat.mul_comm q P,
    budget_iff (amplify hh q) (Nat.mul_pos hp hq) (target_mul hw P),
    outer_iff (amplify hh q) (Nat.mul_pos hp hq) (target_mul hw P)]
  exact ⟨he,he⟩

theorem original_best (hh : HighwayFrom s T P v) (hp : 0<P) (hq : 0<q)
    (hw : Cycle w q) {cs : List (Nat → Bool)} (hc : ∀ u, Member s u ↔ u∈cs)
    (a : Weights) (z : Box) (r : Nat) :
    let d := quote a (scalePoint v q) (P*q) w (best a (scalePoint v q) (P*q) w cs)
    (Budget s z a w q r ↔ d≤P*r) ∧ (Outer s z a w q r ↔ d≤P*r) := by
  dsimp only
  rw [←budget_scale hp,←outer_scale hp,Nat.mul_comm q P]
  exact best_price (amplify hh q) (Nat.mul_pos hp hq) (target_mul hw P) hc a z _

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.original
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.original_best
