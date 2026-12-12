import EightMachine
import AxisTenPool

/-!
# Ten-launch checker with two separate charges

The low ten bits of a card give crossing fees for offsets two and
five. Remaining bits encode a normalized passive mask, in 22 rows
of sixteen columns. Neither offset payment uses any entry below 12.
-/

namespace LangtonsAnt.FreshPieces.Tenth

def bits (g : Nat) := g / 1024
def two (g : Nat) := g % 32
def five (g : Nat) := (g/32) % 32

def credit₂ (v : Nat) := min 2 (v-12)
def credit₅ (w : Nat) := min 1 (w-11) + min 3 (w-14)

def place (g : Nat) (d : Int) : Nat :=
  (g % 2^352) <<< (16*(52+d).toNat)

def bin : Nat → Nat → List Nat
  | 1 => table1
  | 2 => table2
  | 3 => table3
  | 4 => table4
  | 5 => table5
  | 6 => table6
  | 7 => table7
  | 8 => table8
  | 9 => table9
  | _ => fun _ => []

def Stored (k g : Nat) : Prop :=
  g ∈ bin k (bits g % 307) ∧ (k≤4 → g ∈ plain k)

def accept (c b v w : Nat) : Bool :=
  let d := Eight.shiftOf b
  let a := b >>> (16*(52+d).toNat)
  decide (-52≤d) && b == place a d &&
    (bin c (a % 307)).any fun g =>
      bits g == a && decide (two g ≤ v ∧ five g ≤ w) &&
      (decide (4<c) || (plain c).contains g)

def rows (k : Nat) (x y : Int) : List Nat :=
  if k=1 then
    if x=0 then [if y=0 then 10 else 9] else []
  else if k=2 then
    if x=0 then [if y=0 then 10 else 9] else if x=1 then [10] else []
  else if k=3 then
    if x=0 then [if y=0 then 10 else 8]
    else if x=1 then [if y=0 then 9 else 10]
    else if x=2 then [if y=0 then 10 else 9]
    else []
  else List.range 11

def stamp (b : Nat) (p : Point) : Nat := 6*b + 5*Eight.cell p

def tag (b g : Nat) (p : Point) := (stamp b p + bits g)%307

def options (i c k b : Nat) (p : Point) : List Nat :=
  if c<6 ∧ 6≤c+k then bin k ((i+307-stamp b p%307)%307) else plain k

def attach (i c b u v w : Nat) (p : Point)
    (next : Nat → Nat → Nat → Nat → Bool) : Bool :=
  let unavailable := b ||| u
  (unavailable.testBit (Eight.cell p) ||
    (List.range (10-c)).all fun j =>
      (options i c (j+1) b p).all fun g =>
        (rows (j+1) p.1 (p.2%2)).all fun r =>
          let y := (2*r:Int)+p.2%2-12
          let a := place (bits g) (p.2-y)
          if (bits g).testBit (16*(y+12).toNat+p.1.toNat) && (a &&& unavailable) == 0
          then next (c+(j+1)) (a ||| b) (v+two g) (w+five g)
          else true) && next c b v w

def bump (h : Int) (v : Nat) (p q : Point) : Nat :=
  if p.1 < h ∧ h ≤ q.1 then v+1 else v

def solid : Nat → Nat → Nat → Nat → Nat → Direction → Bool
  | 0, _, _, _, _, _ => false
  | f+1, b, v, w, j, d =>
    if 13 ≤ v ∨ 12 ≤ w ∨ j%16=0 then true
    else decide (j%16 < 14 ∧ 16 ≤ j) &&
      let e := turn (b.testBit (j-1)) d
      let q := Eight.jump j e
      let v' := if j%16=2 ∧ q%16=3 then v+1 else v
      let w' := if j%16=5 ∧ q%16=6 then w+1 else w
      solid f (b ^^^ 2^(j-1)) v' w' q e

def check (i : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Point → Direction → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f+1, c, b, u, v, w, p, d =>
    if c=10 then solid 350 b v w (Eight.slot p) d else
    if 11 ≤ c+credit₂ v+credit₅ w then true else
    if p.1 < 0 then accept c b v w
    else decide (p.1 < 13 ∧ -24 ≤ p.2 ∧ p.2 ≤ 24) &&
      attach i c b u v w p fun k a qv qw =>
        let e := turn (a.testBit (Eight.cell p)) d
        let q := move p e
        check i f k (a ^^^ 2^(Eight.cell p)) (u ||| 2^(Eight.cell p))
          (bump 2 qv p q) (bump 5 qw p q) q e

def Passes (f c b u v w : Nat) (p : Point) (d : Direction) : Prop :=
  if c < 6 then ∀ i, i < 307 → check i f c b u v w p d = true
  else ∃ i, i < 307 ∧ check i f c b u v w p d = true

def Block (a n : Nat) : Prop :=
  ∀ i, a≤i → i<a+n → check i 350 1 0 0 0 0 (0,0) .east = true

theorem unit {a : Nat} (h : check a 350 1 0 0 0 0 (0,0) .east = true) :
    Block a 1 := by
  intro i hi hi'
  have : i=a := by omega
  exact this.symm ▸ h

theorem join {a b m n : Nat} (l : Block a m) (r : Block b n)
    (hab : a+m=b := by rfl) : Block a (m+n) := by
  intro i hi hi'
  by_cases h : i<b
  · exact l i hi (by omega)
  · exact r i (by omega) (by omega)

end LangtonsAnt.FreshPieces.Tenth
