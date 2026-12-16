import TenRosterDict

/-! A lower triangle with three nested inner cutoffs. A row of type
zero also tracks its top edge using packed sets of twelve-bit masks.
All other rows have forgotten that edge permanently. -/
namespace LangtonsAnt.Oblique.Ridge
open WidthTen (stripes stripes_test pull pull_test)

def guardBits (i : Nat) (u : Bool) : Nat :=
  if u then stripes 12 i else (2^4096-1) ^^^ stripes 12 i

theorem guardBits_test {i a : Nat} {u : Bool} (ha : a < 4096) (hu : a.testBit i = u) :
    (guardBits i u).testBit a = true := by
  cases u <;> simp only [guardBits,ite_true, Bool.false_eq_true, ite_false,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true ha,stripes_test 12 i a ha,hu] <;> rfl

def bucket (S T i j : Nat) (u v : Bool) : Bool :=
  let M := S &&& guardBits i u &&& guardBits j v
  M &&& pull i u (pull j v T) == M

theorem bucket_sound {S T i j a : Nat} {u v : Bool} (hc : bucket S T i j u v = true)
    (hij : i ≠ j) (ha : a < 4096) (hS : S.testBit a = true)
    (hu : a.testBit i = u) (hv : a.testBit j = v) :
    T.testBit (a ^^^ 2^i ^^^ 2^j) = true := by
  have h' := congrArg (fun m => Nat.testBit m a) (beq_iff_eq.mp hc)
  have hv' : (a ^^^ 2^i).testBit j = v := by simp [hv,Nat.testBit_two_pow_of_ne hij]
  simpa only [Nat.testBit_and, hS, guardBits_test ha hu, guardBits_test ha hv, Bool.true_and,
    pull_test hu, pull_test hv'] using h'


def index (k h : Nat) := 13*k+h
def shift (n : Nat) (up : Bool) := if up then n+1 else n-1

inductive Exit
  | bad
  | clear
  | back (z h : Nat)

/-- Position (k,h) means relative column k+h and weight h.
Each pair changes the weight by zero or two. -/
def walk (q : Nat) : Nat → Nat → Nat → Nat → Bool → Exit
  | 0, _, _, _, _ => .bad
  | n+1, z, k, h, u =>
    if 12 < k+h then .clear
    else if h == 0 then (if k < 7 then .clear else .bad)
    else if k < q then (if k+1 == q && u then .back z h else .bad)
    else
      let i := index k h
      let e := u != z.testBit i
      let j := shift h e
      if 12 < k+j then .clear
      else
        let a := index k j
        let v := e == z.testBit a
        walk q n (z ^^^ 2^i ^^^ 2^a) (shift k (!v)) (shift j v) v

structure Row where
  depth : Nat
  mask : Nat
  lane : Nat → Nat

def base (r : Row) := if r.depth == 0 then 1 else r.depth
def project (q z : Nat) := (z >>> (13*q)) <<< (13*q)
def full := 2^4096 - 1

def link (r t : Row) (z h : Nat) : Nat :=
  if t.depth == 0 then
    if r.depth == 0 && z == t.mask then t.lane h else 0
  else if decide (base r ≤ t.depth) && decide (t.depth ≤ 3) && project t.depth z == t.mask then
    full
  else 0

def door (r : Row) (dest : Nat → Row) (p : Nat) : Nat :=
  if p == 0 then full else
  match walk (base r) 80 r.mask (base r) p false with
  | .bad => 0
  | .clear => full
  | .back z h => link r (dest p) z h

def edge (r : Row) (dest : Nat → Row) (p : Nat) (u c d : Bool) : Bool :=
  let src := r.lane (if u then p else 0)
  let e := u != c
  let j := shift p e
  if 12 < j then true
  else
    let tgt := if e == d then r.lane 0 else door r dest (j-1)
    bucket src tgt (p-1) (j-1) c d

def launch (r : Row) (dest : Nat → Row) (p : Nat) (u : Bool) :=
  (r.lane (if u then p else 0)) == 0 ||
    (edge r dest p u false false && edge r dest p u false true &&
     edge r dest p u true false && edge r dest p u true true)

def ports : List Nat := [2,4,6,8,10,12]

def check (r : Row) (dest : Nat → Row) : Bool :=
  if r.depth == 0 then
    ports.all fun p => launch r dest p false && launch r dest p true
  else decide (r.depth ≤ 3) && ports.all fun p =>
    decide (12 < p+r.depth) || (door r dest p).testBit 0

structure Closed (D : Row → Prop) : Prop where
  initial : ∃ r, D r ∧ r.depth = 0 ∧ r.mask = 0 ∧ (r.lane 0).testBit 0 = true
  step : ∀ r, D r → ∃ dest, (∀ p, D (dest p)) ∧ check r dest = true

end LangtonsAnt.Oblique.Ridge
