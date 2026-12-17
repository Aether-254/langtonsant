import NoisyRate

/-!
# A finite optimizer returning its witness stream
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel Cost

/-- No equality test on streams is needed. The empty-list fallback is
irrelevant for a complete catalogue, which always contains silence. -/
def choose (f : (Nat → Bool) → Nat) : List (Nat → Bool) → (Nat → Bool)
  | [] => silent
  | u::us => List.minOn f (u::us) (by simp)

variable {s : State} {v : Point} {w : Nat → Bool} {cs : List (Nat → Bool)}
  {T P : Nat} {a : Weights}

theorem choose_spec (hc : ∀ u, Member s u ↔ u∈cs) (f : (Nat → Bool) → Nat) :
    Member s (choose f cs) ∧ ∀ u, Member s u → f (choose f cs)≤f u := by
  cases cs with
  | nil =>
    have hs : Member s silent := ⟨zero_limit s,1,by decide,fun _ => rfl⟩
    exact False.elim (List.not_mem_nil ((hc silent).mp hs))
  | cons u us =>
    rw [choose]
    exact ⟨(hc _).mpr List.minOn_mem, fun x hx => List.apply_minOn_le_of_mem ((hc x).mp hx)⟩

def best (a : Weights) (v : Point) (P : Nat) (w : Nat → Bool) (cs : List (Nat → Bool)) :=
  choose (quote a v P w) cs

theorem best_spec (hc : ∀ u, Member s u ↔ u∈cs) (a : Weights)
    (v : Point) (P : Nat) (w : Nat → Bool) :
    let u := best a v P w cs
    Member s u ∧ Floor s a v P w (quote a v P w u) := choose_spec hc _

theorem best_price (hh : HighwayFrom s T P v) (hp : 0<P) (hw : Cycle w P)
    (hc : ∀ u, Member s u ↔ u∈cs) (a : Weights) (z : Box) (r : Nat) :
    let d := quote a v P w (best a v P w cs)
    (Budget s z a w P r ↔ d≤r) ∧ (Outer s z a w P r ↔ d≤r) := by
  obtain ⟨hu,hf⟩ := best_spec hc a v P w
  exact optimizer hh hp hw hu hf z r

theorem best_witness (hh : HighwayFrom s T P v) (hp : 0<P) (hw : Cycle w P)
    (hc : ∀ u, Member s u ↔ u∈cs) (a : Weights) (z : Box) (A : Nat) :
    let u := best a v P w cs
    ∃ t≥A, ∀ k, ∃ p, Covers p z ∧ Reads s p t u (P*k) ∧
      gap p z=k*(mass v-marks u P)+gap (fronts s z t) z ∧
      errors s p w t (P*k)=k*mismatch w u P ∧
      price a s z p w t (P*k)=k*quote a v P w u+a.pad*gap (fronts s z t) z := by
  exact realize hh hp (best_spec hc a v P w).1 hw a z A

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.choose_spec
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.best_spec
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.best_price
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.best_witness
