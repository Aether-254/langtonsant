import SextantBits

namespace LangtonsAnt.Oblique.Flow.Sextant

variable {k i j r x y z n w u : Nat}

theorem spread_bit (hx : x < 2^w) (hr : r < 2^n) (hj : j < w) :
    (spread n w x).testBit (w*r+j) = x.testBit j := by
  induction n generalizing x w r j with
  | zero =>
    rw [Nat.pow_zero] at hr
    simp only [spread,show r=0 by omega,Nat.mul_zero,Nat.zero_add]
  | succ n ih =>
    rw [spread]
    have hh : (x ||| x <<< w) < 2^(w+w) := by
      apply Nat.or_lt_two_pow
      · exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
      · rw [Nat.shiftLeft_eq,Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by decide))
    rw [Nat.pow_succ] at hr
    have hhalf : r/2 < 2^n := by omega
    by_cases he : r%2=0
    · have heq : w*r+j=(w+w)*(r/2)+j := by
        rw [Nat.add_mul,← Nat.mul_add,show r/2+r/2=r by omega]
      rw [heq,ih hh hhalf (by omega),Nat.testBit_or,Nat.testBit_shiftLeft,
        decide_eq_false (by omega),Bool.false_and,Bool.or_false]
    · have heq : w*r+j=(w+w)*(r/2)+(w+j) := by
        rw [Nat.add_mul,← Nat.mul_add,show r/2+r/2=r-1 by omega]
        have h : w*r=w*(r-1)+w := by
          rw [← Nat.mul_succ,show (r-1).succ=r by omega]
        omega
      have hz := Nat.testBit_lt_two_pow (i:=w+j)
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [heq,ih hh hhalf (by omega),Nat.testBit_or,hz,Nat.testBit_shiftLeft,
        decide_eq_true (by omega),show w+j-w=j by omega,Bool.true_and,Bool.false_or]

theorem stripe_bit (hi : i<k) (hr : r<2^k) (hj : j<6) :
    (stripe k i).testBit (6*r+j) = !r.testBit i := by
  let a := 2^(i+1)
  let b := r%a
  have hl : b<a := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hd : r/a < 2^(k-i-1) := by
    rw [Nat.div_lt_iff_lt_mul (by unfold a;exact Nat.pow_pos (by decide))]
    unfold a
    rw [←Nat.pow_add,show k-i-1+(i+1)=k by omega]
    exact hr
  have hsplit : 6*r+j = stride (i+1)*(r/a)+(6*b+j) := by
    have := congrArg (6*·) (Nat.mod_add_div r a)
    rw [Nat.mul_add,←Nat.mul_assoc] at this
    change 6*r+j=6*a*(r/a)+(6*(r%a)+j)
    omega
  have hi' : stride i ≤ stride (i+1) := by
    unfold stride
    rw [Nat.pow_succ]
    omega
  have hh : 2^(stride i)-1 < 2^(stride (i+1)) := by
    have := Nat.pow_le_pow_right (by decide : 0<2) hi'
    have := Nat.pow_pos (by decide : 0<2) (n:=stride i)
    omega
  have hb : 6*b+j < stride (i+1) := by change 6*b+j<6*a;omega
  have ht : b.testBit i = r.testBit i := by
    simp only [b,a,Nat.testBit_mod_two_pow,decide_eq_true (by omega : i<i+1),Bool.true_and]
  rw [stripe,Nat.one_shiftLeft,hsplit,spread_bit hh hd hb,Nat.testBit_two_pow_sub_one,←ht]
  by_cases h : b < 2^i
  · rw [Nat.testBit_lt_two_pow h,decide_eq_true (by unfold stride;omega)]
    rfl
  rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt h) hl,
    decide_eq_false (by unfold stride;omega)]
  rfl

theorem part_succ (x r n : Nat) :
    part x r (n+1) = part x r n + if x.testBit (6*r+n) then 2^n else 0 := by
  unfold part
  rw [Nat.mod_pow_succ,←Nat.testBit_shiftRight,Nat.testBit_eq_decide_div_mod_eq]
  split
  · rename_i h
    rw [of_decide_eq_true h,Nat.mul_one]
  · rename_i h
    have h₀ : (x >>> (6*r))/2^n % 2 = 0 := by simp only [decide_eq_true_eq] at h;omega
    rw [h₀,Nat.mul_zero]

theorem part_lt (x r n : Nat) : part x r n < 2^n :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem part_of_bits (h : ∀ j, j<n → x.testBit (6*r+j) = y.testBit (6*i+j)) :
    part x r n = part y i n := by
  induction n with
  | zero => simp only [part,Nat.pow_zero,Nat.mod_one]
  | succ n ih =>
    rw [part_succ,part_succ,ih (fun j hj => h j (by omega)),h _ (by omega)]

theorem value_spread (hx : x < 2^6) (hr : r<2^k) : value (spread k 6 x) r = x := by
  have h : value (spread k 6 x) r = value x 0 := by
    apply part_of_bits
    intro i hi
    simpa only [Nat.mul_zero,Nat.zero_add] using spread_bit hx hr hi
  simpa [value,part,Nat.mod_eq_of_lt hx] using h

#print axioms stripe_bit
#print axioms value_spread
end LangtonsAnt.Oblique.Flow.Sextant
