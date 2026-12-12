import TwelvePair
import TwelveRoster

/-!
# Paired right-hand replay for span twelve

The right-hand tape begins at absolute x=X+1.  X itself is the leading
column, retained across the replay.  The horizontal coordinate x is
relative to X and the height H is one-based.  Thus x=0 is precisely a
west return, and H=0 or H>13 violates the strip.  The middle substep is
checked as well. A timeout never counts as a successful discharge.
-/
namespace LangtonsAnt.Twelve
open WidthTen (Outcome)

def horizontal (east : Bool) : Direction := if east then .east else .west
def vertical (up : Bool) : Direction := if up then .north else .south
def shift (n : Nat) (up : Bool) := if up then n+1 else n-1

def inBand (H : Nat) : Bool := 0 < H && H ≤ 13

def isSeed (b x H : Nat) (east : Bool) : Bool :=
  east && (H == 3 || H == 5) &&
    let q := b >>> (13*(x-1))
    (q >>> (H-3)) % 2048 == 1626 && Subband.project 13 (H-3) q == WidthTen.seedBits

def paired : Nat → Nat → Nat → Nat → Bool → Outcome
  | 0, _, _, _, _ => .timeout
  | k+1, b, x, H, east =>
    if !inBand H then .wall
    else if x == 0 then .west b ((H:Int)-1)
    else if isSeed b x H east then .seed
    else
      let base := 13*(x-1)
      let i := base+(H-1)
      let up := b.testBit i == east
      let M := shift H up
      if !inBand M then .wall
      else
        let j := base+(M-1)
        let right := b.testBit j != up
        paired k (b ^^^ 2^i ^^^ 2^j) (shift x right) (shift M right) right

def replay (k : Nat) : Replay := fun z e => paired k z 1 (e.toNat+1) true

#print axioms replay
end LangtonsAnt.Twelve
