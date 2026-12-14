import RecordDictionary

/-!
# A binary code for sparse words

With modulus B = 2^q, a full B-block of pending zeroes costs one
bit. Each one costs one flag and a q-bit remainder specifying the
pending zeroes before it. The final incomplete zero run is implicit
in the known word length. All bounds below are finite.
-/
namespace LangtonsAnt.FinitePassage.Span.Code

def bits : Nat → Nat → List Bool
  | 0,_ => []
  | q+1,r => decide (r%2=1)::bits q (r/2)

def readBits : Nat → List Bool → Nat
  | 0,_ => 0
  | _+1,[] => 0
  | q+1,a::xs => (if a then 1 else 0)+2*readBits q xs

theorem bits_length (q r : Nat) : (bits q r).length=q := by
  induction q generalizing r <;> simp_all [bits]

theorem read_bits {q r : Nat} (h : r<2^q) (xs : List Bool) :
    readBits q (bits q r ++ xs) = r := by
  induction q generalizing r with
  | zero => rw [Nat.pow_zero] at h; simp [readBits,show r=0 by omega]
  | succ q ih =>
    rw [Nat.pow_succ] at h
    rw [bits,List.cons_append,readBits,ih (by omega)]
    simp only [decide_eq_true_eq]
    split <;> omega

def encode (q : Nat) : Nat → List Bool → List Bool
  | _,[] => []
  | r,false::xs =>
    if r+1=2^q then false::encode q 0 xs else encode q (r+1) xs
  | r,true::xs => true::(bits q r ++ encode q 0 xs)

theorem length_bound (q r : Nat) (xs : List Bool) :
    2^q * (encode q r xs).length ≤ r+xs.length+2^q*((q+1)*(xs.filter id).length) := by
  induction xs generalizing r with
  | nil => simp [encode]
  | cons x xs ih =>
    cases x
    · rw [encode,List.length_cons,List.filter_cons_of_neg (by decide)]
      split
      next h =>
        rw [List.length_cons,Nat.mul_succ]
        have := ih 0
        omega
      next => have := ih (r+1);omega
    · rw [encode,List.length_cons,List.length_append,bits_length,Nat.mul_succ,Nat.mul_add,
        List.length_cons,List.filter_cons_of_pos (by decide),List.length_cons,
        Nat.mul_succ,Nat.mul_add,Nat.mul_succ]
      have := ih 0
      omega

theorem encode_length (q : Nat) (xs : List Bool) :
    (encode q 0 xs).length ≤ xs.length/(2^q)+(q+1)*(xs.filter id).length := by
  rw [←Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.le_div_iff_mul_le (Nat.two_pow_pos _),
    Nat.mul_comm]
  simpa only [Nat.zero_add] using length_bound q 0 xs

end LangtonsAnt.FinitePassage.Span.Code

#print axioms LangtonsAnt.FinitePassage.Span.Code.read_bits
#print axioms LangtonsAnt.FinitePassage.Span.Code.encode_length
