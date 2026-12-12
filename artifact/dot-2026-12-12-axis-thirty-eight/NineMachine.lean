import EightMachine
import NinePool

/-!
# Charged passive pieces

Each passive piece costs some number of launches and certifies a lower
bound on the total number of eastward crossings of columns two and three.
These charges can be pooled because pieces are removed when read, and a
newly stashed piece earns its charge using only the removed pieces and
the fresh crossings of this flight.
-/

namespace LangtonsAnt.FreshPieces.Nine

def bits (g : Nat) := g / 32
def fee (g : Nat) := g % 32

def bin (k r : Nat) : List Nat :=
  if k=8 then table8 r else
  if k=7 then table7 r else
  if k=6 then table6 r else
  if k=5 then table5 r else
  (plain k).filter fun g => bits g % 67 == r

def Stored (k g : Nat) : Prop :=
  g ∈ bin k (bits g % 67) ∧ (k≤4 → g ∈ plain k)

def accept (c b v : Nat) : Bool :=
  let d := Eight.shiftOf b
  let a := b >>> (16*(54+d).toNat)
  decide (-54≤d) && b == Eight.place a d &&
    (bin c (a % 67)).any fun g =>
      bits g == a && decide (fee g ≤ v) && (decide (4<c) || (plain c).contains g)

def tag (b g : Nat) := (10*b + bits g)%67

def options (i c k b : Nat) : List Nat :=
  if c<5 ∧ 5≤c+k then bin k ((i+67-(10*b)%67)%67) else plain k

def attach (i c b u v : Nat) (p : Point) (next : Nat → Nat → Nat → Bool) : Bool :=
  let unavailable := b ||| u
  (unavailable.testBit (Eight.cell p) ||
    (List.range (9-c)).all fun j =>
      (options i c (j+1) b).all fun g =>
        (Eight.rows (j+1) p.1 (p.2%2)).all fun r =>
          let y := (2*r:Int)+p.2%2-10
          let a := Eight.place (bits g) (p.2-y)
          if (bits g).testBit (16*(y+10).toNat+p.1.toNat) && (a &&& unavailable) == 0
          then next (c+(j+1)) (a ||| b) (v+fee g)
          else true) && next c b v

def bump (v : Nat) (p q : Point) : Nat :=
  if (p.1=1 ∨ p.1=2) ∧ p.1 < q.1 then v+1 else v

def solid : Nat → Nat → Nat → Nat → Direction → Bool
  | 0, _, _, _, _ => false
  | f+1, b, v, j, d =>
    if 22 ≤ v ∨ j%16=0 then true
    else decide (j%16 < 12 ∧ 16 ≤ j) &&
      let e := turn (b.testBit (j-1)) d
      let q := Eight.jump j e
      let v' := if (j%16=2 ∨ j%16=3) ∧ q=j+1 then v+1 else v
      solid f (b ^^^ 2^(j-1)) v' q e

def check (i : Nat) : Nat → Nat → Nat → Nat → Nat → Point → Direction → Bool
  | 0, _, _, _, _, _, _ => false
  | f+1, c, b, u, v, p, d =>
    if c=9 then solid 320 b v (Eight.slot p) d else
    if 40 ≤ 2*c+v then true else
    if p.1 < 0 then accept c b v
    else decide (p.1 < 11 ∧ -24 ≤ p.2 ∧ p.2 ≤ 24) &&
      attach i c b u v p fun k a w =>
        let e := turn (a.testBit (Eight.cell p)) d
        let q := move p e
        check i f k (a ^^^ 2^(Eight.cell p)) (u ||| 2^(Eight.cell p)) (bump w p q) q e

def Passes (f c b u v : Nat) (p : Point) (d : Direction) : Prop :=
  if c < 5 then ∀ i, i < 67 → check i f c b u v p d = true
  else ∃ i, i < 67 ∧ check i f c b u v p d = true

end LangtonsAnt.FreshPieces.Nine
