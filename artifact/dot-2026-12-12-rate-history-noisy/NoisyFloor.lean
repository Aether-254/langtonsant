import NoisyPay

/-!
# The one-block lower bound, charging a switch as a full exception
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel Cost

variable {s : State} {p z : Box} {v : Point} {u w : Nat → Bool}
  {U R t n P d : Nat} {a : Weights}

/-- Lower bound on every periodic candidate at the joint period P. -/
def Floor (s : State) (a : Weights) (v : Point) (P : Nat) (w : Nat → Bool) (d : Nat) :=
  ∀ u, Member s u → d≤quote a v P w u

theorem pay_match (h : Reads s p t u P) (he : tally s z t P=mass v)
    (a : Weights) (w : Nat → Bool) : quote a v P w u≤spent a s z p w t P := by
  have g := lose s p z t P
  rw [he,tally_reads h] at g
  rw [quote,spent,match_errors h]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

theorem pay_step (hf : Floor s a v P w d) (h : Locked s (anchor s) U R)
    (p : Box) (ht : U≤t) (he : tally s z t P=mass v) :
    d+rank s p U t*d≤spent a s z p w t P+rank s p U (t+P)*d := by
  by_cases hr : rank s p U t=rank s p U (t+P)
  · obtain ⟨u,hu,hg⟩ := stable h ht hr
    have hd := Nat.le_trans (hf u hu) (pay_match hg he a w)
    rw [hr]
    exact Nat.add_le_add_right hd _
  have hm := rank_mono s p U (Nat.le_add_right t P)
  have hh := Nat.mul_le_mul_right d
    (show rank s p U t+1≤rank s p U (t+P) by omega)
  rw [Nat.succ_mul] at hh
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.pay_match
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.pay_step
