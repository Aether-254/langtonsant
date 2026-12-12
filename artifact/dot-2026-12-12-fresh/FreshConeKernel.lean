import FreshDepth
/-! Finite certificates for the fresh north-east triangle of depth at most 4.
Here v is the arrival axis at its origin (true = vertical). A launch is
permitted at any boundary port of the correct parity. The table gives
one plus an upper bound on the paid edge crossings so far; zero denotes
an unreachable mask. We check the entire table in the kernel. -/

namespace LangtonsAnt.DiagonalStrip.Fresh.Cone

def idx (p : Point) : Nat :=
  let j := (weight p).toNat
  (if j < 2 then j else if j < 3 then 3 else if j < 4 then 6 else 10) + p.1.toNat

def toll (v : Bool) (p : Point) (d e : Direction) : Nat :=
  if p = (0,0) then
    if v then (if fromAbove e then 1 else 0) else (if fromAbove d then 0 else 1)
  else 0

def scan (n : Nat) (v : Bool) (credit : Nat → Nat) :
    Nat → Nat → Point → Direction → Nat → Bool
  | 0, _, _, _, _ => false
  | f+1, b, p, d, c =>
    if (n : Int) < weight p then true
    else if p.1 < 0 ∨ p.2 < 0 then decide (c ≤ credit b)
    else
      let j := idx p
      let e := turn (b.testBit j) d
      scan n v credit f (b ^^^ 2^j) (move p e) e (c + toll v p d e)

def launch (n : Nat) (v : Bool) (credit : Nat → Nat) (f b i : Nat) : Bool :=
  if i%2 = (if v then 1 else 0) then scan n v credit f b (0,i) .east (credit b)
  else scan n v credit f b (i,0) .north (credit b)

def closedAt (n : Nat) (v : Bool) (credit : Nat → Nat) (f b : Nat) : Bool :=
  if credit b = 0 then true
  else (List.range (n+1)).all (launch n v credit f b)

def pack (K size table b : Nat) : Nat :=
  if b < size then min (K+1) ((table >>> (5*b)) &&& 31) else 0

def block (p : Nat → Bool) : Nat → Nat → Bool
  | 0, a => p a
  | n+1, a => block p n a && block p n (a+2^n)

/-- A closed credit table, with a time-independent cap K. -/
structure Safe (n : Nat) (v : Bool) (K : Nat) (credit : Nat → Nat) (f : Nat) : Prop where
  initial : 1 ≤ credit 0
  bound : ∀ b, credit b ≤ K+1
  safe : ∀ b, closedAt n v credit f b = true

theorem merge {p : Nat → Bool} {n a : Nat}
    (left : block p n a = true) (right : block p n (a+2^n) = true) :
    block p (n+1) a = true := by
  rw [block, left, right]
  rfl

theorem below_pow {p : Nat → Bool} {n a b : Nat}
    (h : block p n a = true) (hl : a ≤ b) (hu : b < a+2^n) : p b = true := by
  induction n generalizing a with
  | zero =>
    rw [Nat.pow_zero] at hu
    rw [show b = a by omega]
    exact h
  | succ n ih =>
    rw [block, Bool.and_eq_true] at h
    rw [Nat.pow_succ] at hu
    by_cases e : b < a+2^n
    · exact ih h.1 hl e
    · exact ih h.2 (by omega) (by omega)

theorem safe_of_block {n K table f bits : Nat} {v : Bool}
    (h0 : 1 ≤ pack K (2^bits) table 0)
    (h : block (closedAt n v (pack K (2^bits) table) f) bits 0 = true) :
    Safe n v K (pack K (2^bits) table) f := by
  refine ⟨h0,?_,?_⟩
  · intro b
    unfold pack
    split
    · exact Nat.min_le_left _ _
    · omega
  · intro b
    by_cases hb : b < 2^bits
    · exact below_pow h (Nat.zero_le b) (by omega)
    · simp [closedAt,pack,hb]

#print axioms safe_of_block
end LangtonsAnt.DiagonalStrip.Fresh.Cone
