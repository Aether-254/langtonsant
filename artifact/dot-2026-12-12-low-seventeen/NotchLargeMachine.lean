import LangtonsAnt

/-!
## Sparse 7×7 corner: one symbolic trace

Shift coordinates by five.  Tested cells have x,y ∈ [1,33] and x+y ≤ 58;
the two outer padding lines permit a checked exit with Nat arithmetic.
The base field is identified with a standard seed eight periods into its
run in the separate soundness proof.  Variables r and s are initially
zero.  The first nonstandard read beyond the three main columns (rows)
selects the only possible extra column (row) for all later branches.
-/
namespace LangtonsAnt.LowBlack.WideNotch

def sampleMask : Nat := 0x400000000400000001c0000000e400000011c0000014e400000191c0000014e400000191c0000014e400000191c0000014e400000191c0000014e400000191c0000014e400000191c0000014fc000001968000001540000001bc0000001680000001e000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000

def permitted (a r x : Nat) : Bool :=
  decide (x < a+7) && (decide (x < a+3) || r == 0 || r == x)

def choose (a r x : Nat) : Nat := if x < a+3 then r else x

def eastWest (x : Nat) : Direction → Nat
  | .east => x+1 | .west => x-1 | _ => x

def upDown (y : Nat) : Direction → Nat
  | .north => y+1 | .south => y-1 | _ => y

def scan (a b : Nat) : Nat → Nat → Nat → Direction → Nat → Nat → Nat → Nat → Bool
  | 0,x,y,_,_,_,_,_ => decide (x < a ∨ y < b)
  | t+1,x,y,d,m,k,r,s =>
    if x < a ∨ y < b then true
    else if x ≤ 33 ∧ y ≤ 33 ∧ x+y ≤ 58 then
      let i := x + 35*y
      let bit := 2^i
      let h := m.testBit i
      let f := fun z =>
        let e := turn z d
        scan a b t (eastWest x e) (upDown y e) e
      if k.testBit i || !(permitted a r x && permitted b s y) then
        f h (m ^^^ bit) k r s
      else
        let k' := k ||| bit
        f h (m ^^^ bit) k' r s && f (!h) m k' (choose a r x) (choose b s y)
    else false

def launch (a b : Nat) := scan a b 2360 11 15 .north sampleMask 0 0 0

end LangtonsAnt.LowBlack.WideNotch
