import SextantBits

/-! The depth-six triangle has 28 cells. Each packet fixes the high
part q of a mask, and tracks all low parts r with nonzero credit. -/
namespace LangtonsAnt.Oblique.Flow.Sextant
open Roof

abbrev Bank := Nat → Nat

def walk (k : Nat) (T : Bank) :
    Nat → Nat → Point → Direction → Nat → Nat → Bool
  | 0,_,_,_,_,_ => false
  | f+1,q,p,d,z,c =>
    if z=0 then true
    else if above 6 p then true
    else if inside 6 p then
      let i := idx p
      if i < k then
        let a := turn false d
        let b := turn true d
        walk k T f q (move p a) a (goWhite k i z) (c+charge true p d a) &&
          walk k T f q (move p b) b (goBlack k i z) (c+charge true p d b)
      else
        let e := turn (q.testBit (i-k)) d
        walk k T f (q ^^^ 2^(i-k)) (move p e) e z (c+charge true p d e)
    else fits k z (T q) c

def launch (k : Nat) (T : Bank) (q j : Nat) :=
  if j%2=0 then walk k T 64 q (0,j) .east (T q) 0
  else walk k T 64 q (j,0) .north (T q) 0

def test (k : Nat) (T : Bank) (q : Nat) : Bool :=
  if T q=0 then true else
    fits k (T q) (spread k 6 53) 0 && (List.range 7).all (launch k T q)

def credit (k : Nat) (T : Bank) (b : Nat) :=
  value (T (b >>> k)) (b % 2^k)

end LangtonsAnt.Oblique.Flow.Sextant
