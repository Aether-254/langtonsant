import SextantOrder

namespace LangtonsAnt.Oblique.Flow.Sextant
variable {r i k b : Nat}

private theorem toggle_zero (h : r.testBit i = false) :
    r ^^^ 2^i = r+2^i := by
  induction i generalizing r with
  | zero =>
    have he : r%2=0 := by simp [Nat.testBit_zero] at h;omega
    rw [Nat.pow_zero,←Nat.mod_add_div (r ^^^ 1) 2,Nat.xor_div_two]
    have hl : (r ^^^ 1)%2=1 := Nat.xor_mod_two_eq_one.mpr (by omega)
    rw [hl,show 1/2=0 by decide,Nat.xor_zero]
    omega
  | succ i ih =>
    rw [Nat.testBit_succ] at h
    have hu : 2^(i+1)/2=2^i := by rw [Nat.pow_succ,Nat.mul_div_cancel _ (by decide)]
    have hl : (r ^^^ 2^(i+1))%2=r%2 := by
      rw [← show 2^1=2 by rfl,Nat.xor_mod_two_pow,
        show 2^(i+1)%2^1=0 by simp,Nat.xor_zero]
    rw [←Nat.mod_add_div (r ^^^ 2^(i+1)) 2,hl,Nat.xor_div_two,hu,ih h,Nat.pow_succ]
    omega

private theorem toggle_one (h : r.testBit i = true) :
    (r ^^^ 2^i)+2^i = r := by
  have h₀ : (r ^^^ 2^i).testBit i=false := by simp [h]
  rw [← toggle_zero h₀,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem go_white (hi : i < k) (hr : r < 2^k) (hc : r.testBit i = false) (z : Nat) :
    value (goWhite k i z) (r ^^^ 2^i) = value z r := by
  apply part_of_bits
  intro j hj
  have he : 6*(r ^^^ 2^i)+j = stride i+(6*r+j) := by
    rw [toggle_zero hc,Nat.mul_add]
    unfold stride
    omega
  rw [goWhite,low,he,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
    Nat.add_sub_cancel_left,Nat.testBit_and,stripe_bit hi hr hj,hc]
  simp

theorem go_black (hi : i < k) (hr : r < 2^k) (hc : r.testBit i = true) (z : Nat) :
    value (goBlack k i z) (r ^^^ 2^i) = value z r := by
  apply part_of_bits
  intro j hj
  have he : stride i+(6*(r ^^^ 2^i)+j) = 6*r+j := by
    have := congrArg (6*·) (toggle_one hc)
    simp only [Nat.mul_add] at this
    unfold stride
    omega
  rw [goBlack,low,Nat.testBit_shiftRight,he,Nat.testBit_xor,Nat.testBit_and,
    stripe_bit hi hr hj,hc]
  simp

theorem split_low (b : Nat) (hi : i < k) :
    (b ^^^ 2^i) >>> k = b >>> k ∧
    (b ^^^ 2^i) % 2^k = (b % 2^k) ^^^ 2^i ∧
    (b % 2^k).testBit i = b.testBit i := by
  have hc : 2^i < 2^k := Nat.pow_lt_pow_right (by decide) hi
  simp only [Nat.xor_div_two_pow,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt hc,
    Nat.xor_zero,Nat.xor_mod_two_pow,Nat.mod_eq_of_lt hc,Nat.testBit_mod_two_pow,
    decide_eq_true hi,Bool.true_and,true_and]

theorem split_high (b : Nat) (hi : k ≤ i) :
    (b ^^^ 2^i) >>> k = (b >>> k) ^^^ 2^(i-k) ∧
    (b ^^^ 2^i) % 2^k = b % 2^k ∧
    (b >>> k).testBit (i-k) = b.testBit i := by
  have he : 2^i=2^(i-k)*2^k := by rw [←Nat.pow_add,Nat.sub_add_cancel hi]
  rw [Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow,Nat.testBit_shiftRight,
    Nat.add_sub_of_le hi,he,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel _ (Nat.pow_pos (by decide)),Nat.mul_mod_left,Nat.xor_zero]
  exact ⟨rfl,rfl,rfl⟩

#print axioms go_white
#print axioms go_black
#print axioms split_low
#print axioms split_high
end LangtonsAnt.Oblique.Flow.Sextant
