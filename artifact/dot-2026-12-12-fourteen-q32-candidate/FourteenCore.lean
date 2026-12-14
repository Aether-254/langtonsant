import FourteenControl

/-!
# Small kernel-reflected finite checks

The bitset iterator is fail-closed: a remaining nonzero word when the
fuel is exhausted rejects the certificate. Its soundness does not rely
on any timing property or even on the order of bit enumeration.
-/
namespace LangtonsAnt.Fourteen.Table

def span (f : Nat → Bool) (i : Nat) : Nat → Bool
  | 0 => true
  | n+1 => span f i n && f (i+n)

def Range (f : Nat → Bool) (i j : Nat) : Prop := ∀ k, i≤k → k<j → f k=true

theorem Range.join {i j k : Nat} {f : Nat → Bool} (a : Range f i j) (b : Range f j k) :
    Range f i k := by
  intro x h l
  by_cases e : x<j
  · exact a x h e
  · exact b x (by omega) l

theorem Range.of_span {i n : Nat} {f : Nat → Bool} (h : span f i n=true) :
    Range f i (i+n) := by
  intro k lo hi
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨rest,last⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : k=i+n
    · rw [e];exact last
    · exact ih rest (by omega)

/-- Fast, untrusted bit selector. For masks of up to 4096 bits the
least set bit is recovered using two tiny residue tables: 2 has order
66 modulo 67 and order 130 modulo 131, with lcm 4290. Even if the
selector were wrong (or given a longer input), a successful check still
covers every bit, as proved below without using these number facts. -/
def pick (m : Nat) : Nat :=
  let bit := m &&& (m ^^^ (m-1))
  let a := (0x21220623300738242d311a08343915251f2e2b321d1b3d093f35123a0b160e264120052f372c1933141e2a1c3c3e110a0d4004361813293b100c0317280f0227010000 >>> (8 * (bit % 67))) &&& 255
  let b := (0x414207436f081f444f707909532035456c506471677a580a1b54152174365e463f6d4d516a6519723d683b7b7d59280b7f1c32555b1625222a7511370d5f2d478140066e1e4e7852346b6366571a14735d3e4c69183c3a7c277e315a2429100c2c80051d77336256135c4b17392630230f2b047661124a382f0e0360492e0248010000 >>> (8 * (bit % 131))) &&& 255
  a + 66 * ((b + 130 - a) % 65)

def every (f : Nat → Bool) : Nat → Nat → Bool
  | 0, m => m==0
  | n+1, m =>
    if m=0 then true else
    let i := pick m
    f i && every f n (m ^^^ (1<<<i))

theorem every_sound {n m : Nat} {f : Nat → Bool} (h : every f n m=true) :
    ∀ i, m.testBit i=true → f i=true := by
  induction n generalizing m with
  | zero =>
    intro i hi
    have hz : m=0 := eq_of_beq h
    simp [hz] at hi
  | succ n ih =>
    intro i hi
    have hn : m≠0 := by intro he;simp [he] at hi
    rw [every,ite_eq_right hn] at h
    obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i=pick m
    · rw [e];exact hp
    · exact ih ht i (by simp [Nat.shiftLeft_eq,hi,Ne.symm e])

def sub (a b : Nat) : Bool := (a &&& b) == a

theorem sub_sound {a b i : Nat} (hs : sub a b=true) (h : a.testBit i=true) :
    b.testBit i=true := by
  have hi : (a &&& b).testBit i=true := by rw [show a &&& b=a from eq_of_beq hs];exact h
  simpa [h] using hi

end LangtonsAnt.Fourteen.Table
