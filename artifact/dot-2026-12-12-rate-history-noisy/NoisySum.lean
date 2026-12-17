import NoisyFloor

/-!
# Telescoping the switch account against an additive mismatch ledger
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Wheel Cost

variable {s : State} {p z : Box} {v : Point} {u w : Nat → Bool}
  {U V R t n P d : Nat} {a : Weights}

theorem spent_add (a : Weights) (s : State) (z p : Box) (hw : Cycle w n)
    (t m : Nat) : spent a s z p w t (n+m)=spent a s z p w t n+
      spent a s z p w (t+n) m := by
  have hd : (defects s p z t (n+m)).length=(defects s p z t n).length+
      (defects s p z (t+n) m).length := by
    have h₁ := window s p z t (n+m)
    have h₂ := window s p z t n
    have h₃ := window s p z (t+n) m
    rw [Nat.add_assoc t n m] at h₃
    omega
  have he : errors s p w t (n+m)=errors s p w t n+errors s p w (t+n) m := by
    unfold errors mismatch
    rw [marks_add]
    have hh (i : Nat) : w (n+i)=w i := by rw [Nat.add_comm,hw]
    simp only [hh,Nat.add_assoc]
  unfold spent
  rw [hd,he,Nat.mul_add,Nat.mul_add]
  omega

theorem pay_sum (hf : Floor s a v P w d) (hw : Cycle w P)
    (h : Locked s (anchor s) U R) (he : ∀ t≥V, tally s z t P=mass v)
    (p : Box) (ht : U≤t) (hv : V≤t) (k : Nat) :
    k*d+rank s p U t*d≤spent a s z p w t (P*k)+rank s p U (t+P*k)*d := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have h₁ := pay_step hf h p ht (he _ hv)
    have h₂ := ih (t:=t+P) (by omega) (by omega)
    rw [Nat.succ_mul,Nat.mul_succ,Nat.add_comm (P*k),spent_add a s z p hw,
      ←Nat.add_assoc t P (P*k)]
    omega

theorem pay_late (hf : Floor s a v P w d) (hw : Cycle w P)
    (h : Locked s (anchor s) U R) (he : ∀ t≥V, tally s z t P=mass v)
    (p : Box) (ht : U≤t) (hv : V≤t) (k : Nat) :
    k*d≤spent a s z p w t (P*k)+2*d := by
  have hg := pay_sum hf hw h he p ht hv k
  have hh := Nat.mul_le_mul_right d (rank_bound s p U (t+P*k))
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.spent_add
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.pay_sum
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.pay_late
