import SextantIntervals

/-!
# Finite windows anchored by a zero just outside each endpoint

The two zeros need not be the outermost support boundaries: the
identities hold even if there is more traffic beyond either zero.
For reconstruction the center itself is never in the right-hand sum.
-/
namespace LangtonsAnt.Pigment.Sextant
set_option maxHeartbeats 820000
variable {q a : Int → Nat} {l : Int} {k : Nat}

theorem Ledger.whole (e : Ledger q a) (x : l≤2) (y : 2<l+k)
    (u : q (l-1)=0) (v : q (l+k)=0) :
    scan (signed q) l k=charge q ∧
    scan (half q) l k=2*scan (fun i => (a i:Int)) l k+charge q := by
  have p := (e.quiet u).1
  have h := (e.quiet v).2
  rw [e.balance,e.mass]
  simp only [side,p,h,orient,Int.ofNat_zero,Int.neg_zero,ite_self,stepFee,
    ite_eq_left x,ite_eq_right (Int.not_le.mpr y)]
  omega

theorem Ledger.left (e : Ledger q a) (y : l+k=2) (u : q (l-1)=0) :
    scan (signed q) l k= -1 := by
  have p := (e.quiet u).1
  rw [e.balance,y,side,side,show (2-1:Int)=1 by rfl,e.fixed,p,stepFee,stepFee]
  rw [ite_eq_left (show l≤2 by omega)]
  simp [orient]

theorem Ledger.right (e : Ledger q a) (v : q (3+k)=0) :
    scan (signed q) 3 k= -(a 2:Int) ∧
    scan (half q) 3 k=2*scan (fun i => (a i:Int)) 3 k+a 2 := by
  have h := (e.quiet v).2
  rw [e.balance,e.mass,side,side,show (3-1:Int)=2 by rfl,h,stepFee,stepFee]
  rw [ite_eq_right (show ¬(3:Int)+k≤2 by omega)]
  simp [orient]
  <;> omega

theorem Ledger.silent (e : Ledger q a) (v : q (3+k)=0) :
    (q 2=3 ↔ scan (signed q) 3 k=0) ∧
    (q 2=3 ↔ scan (half q) 3 k%2=0) ∧
    (q 2≠3 ↔ scan (signed q) 3 k= -1) := by
  have h := e.right v
  have x := e.small 2
  have p := e.center
  omega

def restore (q : Int → Nat) (k : Nat) (black : Bool) :=
  if black then (if scan (signed q) 3 k=0 then 3 else 5) else 2

theorem Ledger.restored (e : Ledger q a) (v : q (3+k)=0)
    {black : Bool} (b : black=true ↔ q 2≠2) :
    restore q k black=q 2 := by
  have x := (e.silent v).1
  have p := e.split
  simp only [restore,b]
  repeat' first | omega | split

#print axioms Ledger.whole
#print axioms Ledger.left
#print axioms Ledger.right
#print axioms Ledger.silent
#print axioms Ledger.restored
end LangtonsAnt.Pigment.Sextant
