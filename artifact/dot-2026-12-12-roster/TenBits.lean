import TenMask

/-!
Vectors of admissible eleven-bit column masks, stored in a natural number.
A single inclusion consists of two guard selections and a signed pull-back
for each flipped bit. This treats up to 2048 local boards at once.
-/
namespace LangtonsAnt.WidthTen

/-- Bit a of stripes k i is bit i of a, for all a below 2^k. -/
def stripes : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, i =>
    if i = k then (2^(2^k) - 1) <<< (2^k)
    else stripes k i ||| (stripes k i <<< (2^k))

theorem stripes_test (k i a : Nat) (ha : a < 2^k) :
    (stripes k i).testBit a = a.testBit i := by
  induction k generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    simp [stripes,this]
  | succ k ih =>
    rw [stripes]
    split
    next h =>
      subst i
      rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases h : a < 2^k
      · simp [Nat.testBit_lt_two_pow h,show ¬ a ≥ 2^k by omega]
      · have he := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega : 2^k ≤ a) ha
        rw [Nat.pow_succ] at ha
        simp [he,show a ≥ 2^k by omega,show a-2^k < 2^k by omega]
    next h =>
      rw [Nat.testBit_or,Nat.testBit_shiftLeft]
      by_cases hsmall : a < 2^k
      · simp [ih a hsmall,show ¬ a ≥ 2^k by omega]
      · have hbits : (stripes k i).testBit a = false := by
          have hbound : ∀ j : Nat, stripes j i < 2^(2^j) := by
            intro j
            induction j with
            | zero => simp [stripes]
            | succ j hi =>
              rw [stripes]
              have hh : 2^(2^(j+1)) = 2^(2^j)*2^(2^j) := by
                rw [Nat.pow_succ 2 j,Nat.mul_two,Nat.pow_add]
              rw [hh]; split
              · rw [Nat.shiftLeft_eq]
                exact Nat.mul_lt_mul_of_pos_right (by have := Nat.two_pow_pos (2^j); omega)
                  (Nat.two_pow_pos _)
              · apply Nat.lt_of_le_of_lt Nat.or_le_add
                rw [Nat.shiftLeft_eq]
                have hj := Nat.mul_le_mul_right (2^(2^j)) hi
                rw [Nat.succ_mul] at hj
                omega
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hbound k)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [Nat.pow_succ] at ha
        have hr : a - 2^k < 2^k := by omega
        have hfirst : (a-2^k).testBit i = a.testBit i := by
          by_cases hik : i < k
          · have h' := Nat.testBit_two_pow_add_gt hik (a-2^k)
            rw [Nat.add_sub_cancel' (by omega : 2^k ≤ a)] at h'
            exact h'.symm
          · have hu : a < 2^i := Nat.lt_of_lt_of_le (by rw [Nat.pow_succ]; exact ha : a < 2^(k+1))
              (Nat.pow_le_pow_right (by decide) (by omega))
            rw [Nat.testBit_lt_two_pow hu,Nat.testBit_lt_two_pow (by omega : a-2^k < 2^i)]
        simp [hbits, show a ≥ 2^k by omega, ih _ hr, hfirst]

theorem single_xor (i a : Nat) :
    (if a.testBit i then (a ^^^ 2^i) + 2^i = a else a ^^^ 2^i = a + 2^i) := by
  induction i generalizing a with
  | zero =>
    have hd : (a ^^^ 1)/2 = a/2 := by rw [Nat.xor_div_two]; simp
    have hm : (a ^^^ 1)%2 = 1 ↔ ¬ a%2 = 1 := by simp [Nat.xor_mod_two_eq_one]
    rw [Nat.testBit_zero,Nat.pow_zero]
    split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega
  | succ i ih =>
    have hd : (a ^^^ 2^(i+1))/2 = a/2 ^^^ 2^i := by
      rw [Nat.xor_div_two,Nat.pow_succ,Nat.mul_div_cancel _ (by decide : 0<2)]
    have hm : (a ^^^ 2^(i+1))%2 = 1 ↔ a%2 = 1 := by
      rw [Nat.xor_mod_two_eq_one, Nat.pow_succ]
      simp
    rw [Nat.testBit_add_one]
    have h := ih (a/2)
    rw [Nat.pow_succ] at hd hm ⊢
    split at h <;> simp_all only [ite_true,ite_false,Bool.false_eq_true] <;> omega

def guardBits (i : Nat) (u : Bool) : Nat :=
  if u then stripes 11 i else (2^2048-1) ^^^ stripes 11 i

theorem guardBits_test {i a : Nat} {u : Bool} (ha : a < 2048) (hu : a.testBit i = u) :
    (guardBits i u).testBit a = true := by
  cases u <;> simp only [guardBits,ite_true, Bool.false_eq_true, ite_false,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true ha,stripes_test 11 i a ha,hu] <;> rfl

def pull (i : Nat) (u : Bool) (T : Nat) : Nat :=
  if u then T <<< (2^i) else T >>> (2^i)

theorem pull_test {i a : Nat} {u : Bool} (hu : a.testBit i = u) (T : Nat) :
    (pull i u T).testBit a = T.testBit (a ^^^ 2^i) := by
  have hx := single_xor i a
  rw [hu] at hx
  cases u
  · change a ^^^ 2^i = a + 2^i at hx
    simp [pull,hx,Nat.add_comm]
  · change (a ^^^ 2^i) + 2^i = a at hx
    simp only [pull,ite_true,Nat.testBit_shiftLeft]
    rw [decide_eq_true (show a ≥ 2^i by omega),Bool.true_and,show a-2^i = a ^^^ 2^i by omega]

def bucket (S T i j : Nat) (u v : Bool) : Bool :=
  let M := S &&& guardBits i u &&& guardBits j v
  M &&& pull i u (pull j v T) == M

theorem bucket_sound {S T i j a : Nat} {u v : Bool} (hc : bucket S T i j u v = true)
    (hij : i ≠ j) (ha : a < 2048) (hS : S.testBit a = true)
    (hu : a.testBit i = u) (hv : a.testBit j = v) :
    T.testBit (a ^^^ 2^i ^^^ 2^j) = true := by
  have h' := congrArg (fun m => Nat.testBit m a) (beq_iff_eq.mp hc)
  have hv' : (a ^^^ 2^i).testBit j = v := by simp [hv,Nat.testBit_two_pow_of_ne hij]
  simpa only [Nat.testBit_and, hS, guardBits_test ha hu, guardBits_test ha hv, Bool.true_and,
    pull_test hu, pull_test hv'] using h'

#print axioms bucket_sound
end LangtonsAnt.WidthTen
