import EdgeRoof

/-!
Dual credit version of the fresh triangle check. Times outside the
triangle need not satisfy a global height bound. The two payments count
crossings of the base site's west and south edges, respectively.
-/
namespace LangtonsAnt.Oblique.Flow.Roof

def idx (p : Point) :=
  let j := (weight p).toNat
  j * (j+1) / 2 + p.1.toNat

abbrev Credit := Nat → Nat

def balance (C : Credit) (b : Nat) (u : Bool) :=
  if u then C b % 32 else C b / 32

def scan (n : Nat) (C : Credit) :
    Nat → Nat → Point → Direction → Nat → Nat → Bool
  | 0,_,_,_,_,_ => false
  | f+1,b,p,d,x,y =>
    if above n p then true
    else if inside n p then
      let i := idx p
      let e := turn (b.testBit i) d
      scan n C f (b ^^^ 2^i) (move p e) e
        (x + charge true p d e) (y + charge false p d e)
    else decide (x ≤ balance C b true ∧ y ≤ balance C b false)

def launch (n : Nat) (C : Credit) (fuel b j : Nat) :=
  let x := balance C b true
  let y := balance C b false
  if j%2 = n%2 then scan n C fuel b (0,j) .east x y
  else scan n C fuel b (j,0) .north x y

def test (n K fuel : Nat) (C : Credit) (b : Nat) : Bool :=
  if C b = 0 then true else
    decide (balance C b true ≤ K+1 ∧ balance C b false ≤ K+1) &&
      (List.range (n+1)).all (launch n C fuel b)

structure Safe (n K fuel : Nat) (C : Credit) : Prop where
  initial : 1 ≤ balance C 0 true ∧ 1 ≤ balance C 0 false
  closed : ∀ b, test n K fuel C b = true

def block (p : Nat → Bool) : Nat → Nat → Bool
  | 0,a => p a
  | k+1,a => block p k a && block p k (a+2^k)

theorem merge {p : Nat → Bool} {n a : Nat} (h : block p n a = true)
    (j : block p n (a+2^n) = true) : block p (n+1) a = true := by
  rw [block,h,j];rfl

theorem block_at {p : Nat → Bool} {k a b : Nat} (h : block p k a = true)
    (hl : a ≤ b) (hr : b < a+2^k) : p b=true := by
  induction k generalizing a with
  | zero => rw [Nat.pow_zero] at hr;rw [show b=a by omega];exact h
  | succ k ih =>
    rw [block,Bool.and_eq_true] at h
    rw [Nat.pow_succ] at hr
    by_cases ht : b < a+2^k
    · exact ih h.1 hl ht
    exact ih h.2 (by omega) (by omega)

theorem safe_of_block {n K fuel k : Nat} {C : Credit}
    (h₀ : 1 ≤ balance C 0 true ∧ 1 ≤ balance C 0 false)
    (hout : ∀ b, 2^k ≤ b → C b = 0)
    (h : block (test n K fuel C) k 0 = true) : Safe n K fuel C := by
  refine ⟨h₀,fun b => ?_⟩
  by_cases hb : b < 2^k
  · exact block_at h (Nat.zero_le _) (by omega)
  simp [test,hout b (by omega)]

#print axioms safe_of_block
end LangtonsAnt.Oblique.Flow.Roof
