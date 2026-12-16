import SextantTotals

/-!
# Recovering the count of one deleted cell

The decoder takes the histogram with an erasure at i and one bit,
the color there at the end of the half-open count interval. The
bit is the parity of that count. For i=2 only the right side and
the bit are used; otherwise the center charge is still visible.
-/
namespace LangtonsAnt.Pigment.Sextant
set_option maxHeartbeats 810000
variable {q a : Int → Nat} {l i : Int} {k m : Nat}

def erase (q : Int → Nat) (i j : Int) := if i=j then 0 else q j
def decoder (q : Int → Nat) (l i : Int) (m k : Nat) (black : Bool) : Nat :=
  if i=2 then restore q k black
  else
    let z := charge q-scan (signed q) l m-scan (signed q) (i+1) k
    (2*orient i z - (if black then 1 else 0)).toNat

theorem erase_outside (h : i<l ∨ l+m≤i) :
    scan (signed (erase q i)) l m=scan (signed q) l m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have x : i≠l+m := by omega
    rw [scan,scan,ih (by omega)]
    simp [signed,half,erase,x]

theorem Ledger.omit (e : Ledger q a) (x : l≤2) (y : 2<i+1+k) (j : l+m=i)
    (u : q (l-1)=0) (v : q (i+1+k)=0) :
    charge q-scan (signed q) l m-scan (signed q) (i+1) k = signed q i := by
  have p := (e.quiet u).1
  have h := (e.quiet v).2
  have b : side a l=0 := by simp [side,p,orient]
  have w : side a (i+1+k)=0 := by simp [side,h,orient]
  have c : stepFee q l=0 := ite_eq_left x
  have d : stepFee q (i+1+k)=charge q := ite_eq_right (Int.not_le.mpr y)
  rw [e.balance,e.balance,j,e.delta,b,w,c,d]
  omega

theorem count_from_parity {black : Bool} (h : black=true ↔ q i%2=1) :
    (2*orient i (signed q i) - (if black then 1 else 0)).toNat=q i := by
  simp only [signed,orient,half,h]
  repeat' first | omega | split

theorem Ledger.decode (e : Ledger q a) (x : l≤2) (y : 2<i+1+k) (j : l+m=i)
    (u : q (l-1)=0) (v : q (i+1+k)=0)
    {black : Bool} (h : black=true ↔ q i%2=1) :
    decoder (erase q i) l i m k black=q i := by
  by_cases c : i=2
  · subst c
    rw [decoder,ite_eq_left rfl,restore,erase_outside (by omega)]
    have z : black=true ↔ q 2≠2 := by rw [h];have b:=e.split;omega
    exact e.restored v z
  have b : charge (erase q i)=charge q := by simp [charge,erase,c]
  simp only [decoder,c,ite_false,b,erase_outside (show i<l ∨ l+m≤i by omega),
    erase_outside (show i<i+1 ∨ (i+1+(k:Int))≤i by omega)]
  rw [e.omit x y j u v]
  exact count_from_parity h

#print axioms erase_outside
#print axioms Ledger.omit
#print axioms count_from_parity
#print axioms Ledger.decode
end LangtonsAnt.Pigment.Sextant
