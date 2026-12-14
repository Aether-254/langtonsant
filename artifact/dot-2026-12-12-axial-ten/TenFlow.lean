import TenBits

/-!
# Two-step traffic through one symbolic column

`west` collects colors permitting arbitrary re-entry from the left.
`inbound y` denotes colors allowed at a westbound visit in row `y`.
For a landing row `m` and a heading `r`, take the union of the two
possible incoming vertical arcs. Each arc can originate in either kind
of horizontal visit. Transverse exits need no continuation.
-/

namespace LangtonsAnt.AxialTen

structure Row where
  seam : Nat
  right : Nat
  west : Nat
  inbound : Nat → Nat
  link : Nat → Nat
  fuel : Nat → Nat

def Row.source (R : Row) (y : Nat) (e : Bool) : Nat :=
  if e then R.west else R.inbound y

def Row.arc (R : Row) (y m : Nat) (u r : Bool) : Nat :=
  pass (pass R.west y u ||| pass (R.inbound y) y (!u)) m (r != u)

def Row.flow (R : Row) (m : Nat) (r : Bool) : Nat :=
  (if m=0 then 0 else R.arc (m-1) m true r) |||
  (if m=9 then 0 else R.arc (m+1) m false r)

variable {R : Row} {c y m : Nat} {e u r : Bool}

theorem toggle_lt (hc : c<1024) (hy : y<10) : c ^^^ 2^y < 1024 :=
  Nat.xor_lt_two_pow (n:=10) hc (Nat.pow_lt_pow_right (by decide) hy)

private theorem arc_mem (hc : c<1024) (hy : y<10) (hm : m<10)
    (hv : (R.source y e).testBit c)
    (hu : (c.testBit y == e) = u) (hr : ((c ^^^ 2^y).testBit m != u) = r) :
    (R.arc y m u r).testBit (c ^^^ 2^y ^^^ 2^m) = true := by
  unfold Row.arc
  apply pass_mem (toggle_lt hc hy) hm
  · rw [Nat.testBit_or, Bool.or_eq_true]
    cases e
    · right
      exact pass_mem hc hy hv (by cases h : c.testBit y <;> cases u <;> simp_all)
    · left
      exact pass_mem hc hy hv (by cases h : c.testBit y <;> cases u <;> simp_all)
  · cases r <;> cases u <;> cases h : (c ^^^ 2^y).testBit m <;> simp_all

theorem flow_mem (hc : c<1024) (hy : y<10) (hm : m<10)
    (hv : (R.source y e).testBit c)
    (hu : (c.testBit y == e) = u) (hr : ((c ^^^ 2^y).testBit m != u) = r)
    (hstep : (m:Int) = y + if u then 1 else -1) :
    (R.flow m r).testBit (c ^^^ 2^y ^^^ 2^m) = true := by
  have h := arc_mem hc hy hm hv hu hr
  rw [Row.flow,Nat.testBit_or,Bool.or_eq_true]
  cases u
  · right
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    rw [ite_eq_right (by omega), show m+1=y by omega]
    exact h
  · left
    simp only [↓reduceIte] at hstep
    rw [ite_eq_right (by omega), show m-1=y by omega]
    exact h

def inside (S T : Nat) : Bool := (S &&& T) == S

theorem inside_mem {S T : Nat} (hi : inside S T) (hv : S.testBit c) :
    T.testBit c = true := by
  have he : (S &&& T) = S := beq_iff_eq.mp hi
  have h := congrArg (fun b => b.testBit c) he
  simpa [Nat.testBit_and,hv] using h

end LangtonsAnt.AxialTen
