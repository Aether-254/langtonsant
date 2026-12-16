import Init

/-!
# A signed and an unsigned ledger for the third-row histogram

The row is indexed by i from left to right in index space, i.e. Qᵢ =
(−i,i−3) in INLET's coordinates. The signed sum has positive coefficients
at even indices, independent of the interval's lower endpoint.
-/
namespace LangtonsAnt.Pigment.Sextant
set_option maxHeartbeats 890000
variable {q a : Int → Nat}

def half (q : Int → Nat) (i : Int) : Int := ((q i+1)/2:Nat)
def charge (q : Int → Nat) : Int := if q 2=2 then -1 else 1
def stepFee (q : Int → Nat) (i : Int) : Int := if i≤2 then 0 else charge q
def orient (i x : Int) := if i%2=0 then x else -x
def side (a : Int → Nat) (l : Int) := orient (l-1) (a (l-1))
def signed (q : Int → Nat) (i : Int) := orient i (half q i)

def scan (f : Int → Int) (l : Int) : Nat → Int
  | 0 => 0
  | k+1 => scan f l k + f (l+(k:Int))

structure Ledger (q a : Int → Nat) : Prop where
  small : ∀ i, a i≤1
  fixed : a 1=1
  center : q 2=3 ↔ a 2=0
  split : q 2=2 ∨ q 2=3 ∨ q 2=5
  eq : ∀ i, half q i=(a i:Int)+a (i-1)+ (if i=2 then charge q else 0)

theorem Ledger.delta (e : Ledger q a) (i : Int) :
    signed q i=side a (i+1)-side a i + stepFee q (i+1)-stepFee q i := by
  unfold signed side orient stepFee
  rw [e.eq,show i+1-1=i by omega]
  by_cases c : i=2
  · subst i;simp
  rw [ite_eq_right c]
  repeat' first | omega | split

theorem Ledger.balance (e : Ledger q a) (l : Int) (k : Nat) :
    scan (signed q) l k=side a (l+k)-side a l + stepFee q (l+k)-stepFee q l := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan,ih,e.delta,show l+((k+1:Nat):Int)=l+(k:Int)+1 by omega]
    omega

theorem Ledger.mass (e : Ledger q a) (l : Int) (k : Nat) :
    scan (half q) l k=2*scan (fun i => (a i:Int)) l k
      + a (l-1)-a (l+k-1) + stepFee q (l+k)-stepFee q l := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan,scan,ih,e.eq,show l+((k+1:Nat):Int)-1=l+(k:Int) by omega]
    unfold stepFee
    repeat' first | omega | split

#print axioms Ledger.delta
#print axioms Ledger.balance
#print axioms Ledger.mass
end LangtonsAnt.Pigment.Sextant
