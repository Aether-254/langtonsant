import EdgeCone

/-!
Parallel comparison of unsigned six-bit lanes. A split selects a bit
of the low mask index, pays for the flip by a shift, and carries the
original credit to the new index. No arithmetic carry crosses a lane.
-/
namespace LangtonsAnt.Oblique.Flow.Sextant

def spread : Nat → Nat → Nat → Nat
  | 0,_,x => x
  | n+1,w,x => spread n (w+w) (x ||| (x <<< w))

def stride (i : Nat) := 6 * 2^i
def stripe (k i : Nat) :=
  spread (k-i-1) (stride (i+1)) ((1 <<< stride i)-1)

def low (k i z : Nat) := z &&& stripe k i

def goWhite (k i z : Nat) := low k i z <<< stride i
def goBlack (k i z : Nat) := (z ^^^ low k i z) >>> stride i

def anyBit : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,z => z ||| (anyBit n z >>> 1)

/-- At each bit position the more significant unequal bit wins.
Move the answer one position left for the next iteration. -/
def greater : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,u => u
  | n+1,x,y,u =>
    let t := greater n x y u
    (t ^^^ ((t ^^^ x) &&& (x ^^^ y))) <<< 1

def fits (k x y extra : Nat) : Bool :=
  let u := if extra = 0 then 0 else anyBit 6 x
  decide (extra ≤ 1) && ((greater 6 x y u &&& (spread k 6 1 <<< 6)) == 0)

def part (x r n : Nat) := (x >>> (6*r)) % 2^n
def value (x r : Nat) := part x r 6

end LangtonsAnt.Oblique.Flow.Sextant
