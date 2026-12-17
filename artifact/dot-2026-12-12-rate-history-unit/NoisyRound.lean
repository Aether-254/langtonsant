import NoisyJoint

/-!
# Rounding block counts without changing the comparison prefix
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

open Cost

variable {s : State} {z p : Box} {w u : Nat → Bool} {t n m P q r K : Nat}
  {a : Weights}

theorem mismatch_mono (w u : Nat → Bool) (h : n≤m) :
    mismatch w u n≤mismatch w u m := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold mismatch
  rw [marks_add]
  omega

theorem price_mono (a : Weights) (s : State) (z p : Box) (w : Nat → Bool)
    (t : Nat) (h : n≤m) : price a s z p w t n≤price a s z p w t m :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (mismatch_mono _ _ h)) _

theorem round_up (h : 0<P) (k : Nat) : ∃ l, k≤P*l ∧ P*l≤k+P := by
  have hu := Nat.mod_lt k h
  have hd := Nat.mod_add_div k P
  refine ⟨k/P+1,?_⟩
  rw [Nat.mul_succ]
  omega

theorem trim {k l : Nat} (hk : k≤P*l) (hl : P*l≤k+P)
    (he : price a s z p w t (q*P*l)≤l*(P*r)+K) :
    price a s z p w t (q*k)≤k*r+(K+P*r) := by
  rw [Nat.mul_assoc q P l,←Nat.mul_assoc l P r,Nat.mul_comm l P] at he
  have hm := price_mono a s z p w t (Nat.mul_le_mul_left q hk)
  have hr := Nat.mul_le_mul_right r hl
  rw [Nat.add_mul] at hr
  omega

theorem expand {k : Nat} (he : price a s z p w t (q*(P*k))≤P*k*r+K) :
    price a s z p w t (q*P*k)≤k*(P*r)+K := by
  rw [Nat.mul_assoc q P k,Nat.mul_left_comm k P r,←Nat.mul_assoc P k r]
  exact he

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.mismatch_mono
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.price_mono
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.round_up
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.trim
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy.expand
