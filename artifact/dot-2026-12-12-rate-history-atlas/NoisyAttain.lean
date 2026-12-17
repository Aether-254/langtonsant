import NoisyStandard

/-!
# Realizing the actual selected standard word at a common start
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel Cost

variable {s : State} {v : Point} {w : Nat → Bool} {T q : Nat}

theorem standard_witness (h : StandardHighwayFrom s T v)
    (hw : Cycle w (104*q)) (a : Weights) (z : Box) (A : Nat) :
    let u := winner a q w
    ∃ t≥A, ∀ k, ∃ p, Covers p z ∧ Reads s p t u (104*q*k) ∧
      gap p z=k*(q*fee u)+gap (fronts s z t) z ∧
      errors s p w t (104*q*k)=k*mismatch w u (104*q) ∧
      price a s z p w t (104*q*k)=k*optimum a q w+a.pad*gap (fronts s z t) z := by
  let u := winner a q w
  have hu : Member s u := (standard h).mpr (winner_spec a q w).1
  have hc := physical_period h.1 (by decide) hu
  obtain ⟨t,ht,he⟩ := exact_price h.1 (by decide) hu z A
  refine ⟨t,ht,fun k => ?_⟩
  obtain ⟨p,hp,hm,hg⟩ := he (q*k)
  rw [←Nat.mul_assoc] at hm
  rw [standard_mass h,Nat.mul_comm q k,Nat.mul_assoc] at hg
  have hg' : gap p z=k*(q*fee u)+gap (fronts s z t) z := hg
  have hc' : Cycle u (104*q) := fun i => hc.mul i q
  have hm' := (match_errors hm w).trans (mismatch_mul hw hc' k)
  refine ⟨p,hp,hm,hg',hm',?_⟩
  rw [price,hg',hm',optimum,score,Nat.mul_add,Nat.mul_add k,
    Nat.mul_left_comm a.pad k,Nat.mul_left_comm a.err k]
  dsimp only [u]
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.standard_witness
