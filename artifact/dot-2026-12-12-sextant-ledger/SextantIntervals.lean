import SextantLedger

/-!
# Sharp endpoint ranges for corrected alternating intervals

An interval [l,l+k) containing 2 pays one central charge. After
removing it we give the lower index positive sign (not the even
indices); the endpoints then appear as a difference for even k and
as a sum for odd k. No global support hypothesis is needed.
-/
namespace LangtonsAnt.Pigment.Sextant
set_option maxHeartbeats 850000
variable {q a : Int → Nat} {l : Int} {k : Nat}

def correction (q : Int → Nat) (l : Int) (k : Nat) : Int :=
  if l≤2 ∧ 2<l+k then charge q else 0
def swing (q : Int → Nat) (l : Int) (k : Nat) : Int :=
  orient l (scan (signed q) l k - correction q l k)

theorem fee (q : Int → Nat) (l : Int) (k : Nat) :
    stepFee q (l+k)-stepFee q l=correction q l k := by
  unfold stepFee correction
  repeat' first | omega | split

theorem Ledger.ends (e : Ledger q a) (l : Int) (k : Nat) :
    swing q l k=if k%2=0 then (a (l-1):Int)-a (l+k-1)
      else (a (l-1):Int)+a (l+k-1) := by
  unfold swing
  rw [e.balance,←fee]
  unfold side orient
  repeat' first | omega | split

theorem Ledger.bounds (e : Ledger q a) (l : Int) (k : Nat) :
    (k%2=0 → -1≤swing q l k ∧ swing q l k≤1) ∧
    (k%2=1 → 0≤swing q l k ∧ swing q l k≤2) := by
  rw [e.ends]
  have x := e.small (l-1)
  have y := e.small (l+k-1)
  split <;> omega

theorem Ledger.away (e : Ledger q a) (h : l+k≤2 ∨ 2<l) :
    (k%2=0 → -1≤scan (signed q) l k ∧ scan (signed q) l k≤1) ∧
    (k%2=1 → 0≤orient l (scan (signed q) l k) ∧ orient l (scan (signed q) l k)≤2) := by
  have b := e.bounds l k
  have c : correction q l k=0 := ite_eq_right (by omega)
  unfold swing at b
  rw [c,Int.sub_zero] at b
  refine ⟨?_,b.2⟩
  intro w
  have a := b.1 w
  unfold orient at a
  split at a <;> omega

theorem Ledger.quiet (e : Ledger q a) (h : q l=0) : a l=0 ∧ a (l-1)=0 := by
  have y := e.eq l
  have b := e.split
  have u : l≠2 := by intro r;subst l;omega
  rw [half,h,ite_eq_right u] at y
  omega

#print axioms fee
#print axioms Ledger.ends
#print axioms Ledger.bounds
#print axioms Ledger.away
#print axioms Ledger.quiet
end LangtonsAnt.Pigment.Sextant
