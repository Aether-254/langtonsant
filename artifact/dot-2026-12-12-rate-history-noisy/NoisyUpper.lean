import NoisyLower
import CostUpper

/-!
# Every candidate price has an exact common-start realization
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel Cost

variable {s : State} {p z : Box} {v : Point} {u w : Nat → Bool}
  {T P d : Nat} {a : Weights}

/-- Additive-constant budgets. Neither the observer nor the start is
fixed from one tested length to the next. -/
def Budget (s : State) (z : Box) (a : Weights) (w : Nat → Bool) (P r : Nat) :=
  ∃ K, ∀ k, ∃ t p, price a s z p w t (P*k)≤k*r+K

/-- Stronger: one arbitrarily late aligned start and observers enlarging
the fixed baseline. -/
def Outer (s : State) (z : Box) (a : Weights) (w : Nat → Bool) (P r : Nat) :=
  ∀ A, ∃ t≥A, ∃ K, ∀ k, ∃ p, Covers p z ∧ price a s z p w t (P*k)≤k*r+K

theorem Outer.relax (h : Outer s z a w P d) : Budget s z a w P d := by
  obtain ⟨t,_,K,he⟩ := h 0
  refine ⟨K,fun k => ?_⟩
  obtain ⟨p,_,hg⟩ := he k
  exact ⟨t,p,hg⟩

theorem realize (hh : HighwayFrom s T P v) (hp : 0<P)
    (hu : Member s u) (hw : Cycle w P) (a : Weights) (z : Box) (A : Nat) :
    ∃ t≥A, ∀ k, ∃ p, Covers p z ∧ Reads s p t u (P*k) ∧
      gap p z=k*(mass v-marks u P)+gap (fronts s z t) z ∧
      errors s p w t (P*k)=k*mismatch w u P ∧
      price a s z p w t (P*k)=k*quote a v P w u+a.pad*gap (fronts s z t) z := by
  obtain ⟨t,ht,he⟩ := exact_price hh hp hu z A
  refine ⟨t,ht,fun k => ?_⟩
  obtain ⟨p,hp',hm,hg⟩ := he k
  have hm' := (match_errors hm w).trans (mismatch_mul hw (physical_period hh hp hu) k)
  refine ⟨p,hp',hm,hg,hm',?_⟩
  rw [price,hg,hm',quote,Nat.mul_add,Nat.mul_add k,
    Nat.mul_left_comm a.pad k,Nat.mul_left_comm a.err k]
  omega

theorem achieve (hh : HighwayFrom s T P v) (hp : 0<P) (hw : Cycle w P)
    (hu : Member s u) (hd : quote a v P w u≤d) (z : Box) :
    Outer s z a w P d := by
  intro A
  obtain ⟨t,ht,he⟩ := realize hh hp hu hw a z A
  refine ⟨t,ht,a.pad*gap (fronts s z t) z,fun k => ?_⟩
  obtain ⟨p,hp',_,_,_,hg⟩ := he k
  refine ⟨p,hp',?_⟩
  rw [hg]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.Outer.relax
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.realize
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.achieve
