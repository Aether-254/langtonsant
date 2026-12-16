import SextantOrder

namespace LangtonsAnt.Oblique.Flow.Sextant
variable {x y k r n j t : Nat}

theorem anyBit_set (h : x.testBit (t+j) = true) (hj : j<n) :
    (anyBit n x).testBit t = true := by
  induction n generalizing t j with
  | zero => omega
  | succ n ih =>
    rw [anyBit,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
    cases j with
    | zero => exact .inl h
    | succ j =>
      right
      exact ih (j:=j) (by rw [show 1+t+j=t+j.succ by omega];exact h) (by omega)

theorem anyBit_value (h : 0 < value x r) : (anyBit 6 x).testBit (6*r) = true := by
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_gt h)
  simp only [value,part,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Bool.and_eq_true,
    decide_eq_true_eq] at hi
  exact anyBit_set hi.2 hi.1

private theorem mux (t x y : Bool) :
    (t ^^ ((t ^^ x) && (x ^^ y))) = (if x=y then t else x) := by
  cases t <;> cases x <;> cases y <;> decide

theorem greater_bit (n x y u r : Nat) :
    (greater n x y u).testBit (6*r+n) = true ↔
    part y r n < part x r n ∨ (part y r n = part x r n ∧ u.testBit (6*r) = true) := by
  induction n with
  | zero =>
    simp only [greater,part,Nat.pow_zero,Nat.mod_one,Nat.add_zero,Nat.lt_irrefl,
      false_or,true_and]
  | succ n ih =>
    rw [greater,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
      show 6*r+n.succ-1=6*r+n by omega,Nat.testBit_xor,Nat.testBit_and,
      Nat.testBit_xor,Nat.testBit_xor,mux,part_succ,part_succ]
    have := part_lt x r n
    have := part_lt y r n
    cases hx : x.testBit (6*r+n) <;> cases hy : y.testBit (6*r+n) <;>
      simp [ih] <;> omega

theorem fits_bound {c : Nat} (h : fits k x y c = true) (hr : r < 2^k)
    (hx : 0 < value x r) : value x r + c ≤ value y r := by
  unfold fits at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hbit := congrArg (fun z : Nat => z.testBit (6*r+6)) h.2
  have hflag : (spread k 6 1 <<< 6).testBit (6*r+6) = true := by
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
      show 6*r+6-6=6*r+0 by omega,spread_bit (by decide) hr (by decide)]
    decide
  simp only [Nat.testBit_and,hflag,Bool.and_true,Nat.zero_testBit] at hbit
  have hf : ¬ (greater 6 x y (if c=0 then 0 else anyBit 6 x)).testBit (6*r+6) = true := by
    rw [hbit];decide
  rw [greater_bit] at hf
  have hp := anyBit_value hx
  unfold value at *
  by_cases h₀ : c=0
  · omega
  rw [ite_eq_right h₀,hp] at hf
  have := h.1
  simp only [and_true] at hf
  omega

#print axioms fits_bound
end LangtonsAnt.Oblique.Flow.Sextant
