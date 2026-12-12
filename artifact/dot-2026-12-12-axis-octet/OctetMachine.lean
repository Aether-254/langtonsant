import LangtonsAnt
import OctetPool

/-!
# An eight-launch search without a restriction on entry height

Each passive mask is normalized into 26 rows. During a launch it may
rejoin the active board at any compatible height. On the first merge
taking active cost to at least five a residue selects the unique shard.
A full-cost replay is deterministic, with the column plus one in the
low five bits of its position. Both capture tests inspect an entire
prospective seed in the forward half-strip.
-/

namespace LangtonsAnt.FreshPieces.Octet

def cell (p : Point) : Nat := 32*(p.2+40).toNat+p.1.toNat
def slot (p : Point) : Nat := 32*(p.2+40).toNat+(p.1+1).toNat
def unpack (j : Nat) : Point := (((j%32:Nat):Int)-1,((j/32:Nat):Int)-40)

def jump (j : Nat) : Direction → Nat
  | .north => j+32
  | .east => j+1
  | .south => j-32
  | .west => j-1

def place (g : Nat) (d : Int) : Nat :=
  (g % 2^832) <<< (32*(24+d).toNat)

def shiftOf (b : Nat) : Int := (2*(b.log2/64):Nat) - (48:Int)

def bin : Nat → Nat → List Nat
  | 1 => table1
  | 2 => table2
  | 3 => table3
  | 4 => table4
  | 5 => table5
  | 6 => table6
  | 7 => table7
  | _ => fun _ => []

def Stored (k g : Nat) : Prop :=
  g ∈ bin k (g % 31) ∧ (k≤3 → g ∈ plain k)

def accept (c b : Nat) : Bool :=
  let d := shiftOf b
  let g := b >>> (32*(24+d).toNat)
  decide (-24≤d) && b == place g d &&
    (bin c (g % 31)).contains g && (decide (3<c) || (plain c).contains g)

def rows (k : Nat) (x y : Int) : List Nat :=
  if k=1 then
    if x=0 then [if y=0 then 12 else 11] else []
  else if k=2 then
    if x=0 then [if y=0 then 12 else 11] else if x=1 then [12] else []
  else if k=3 then
    if x=0 then [if y=0 then 12 else 10]
    else if x=1 then [if y=0 then 11 else 12]
    else if x=2 then [if y=0 then 12 else 11]
    else []
  else List.range 13

def stamp (b : Nat) (p : Point) : Nat := 6*b + 5*cell p
def tag (b g : Nat) (p : Point) := (stamp b p + g)%31

def options (i c k b : Nat) (p : Point) : List Nat :=
  if c<5 ∧ 5≤c+k then bin k ((i+31-stamp b p%31)%31) else plain k

def attach (i c b u : Nat) (p : Point) (next : Nat → Nat → Bool) : Bool :=
  let unavailable := b ||| u
  (unavailable.testBit (cell p) ||
    (List.range (8-c)).all fun j =>
      (options i c (j+1) b p).all fun g =>
        (rows (j+1) p.1 (p.2%2)).all fun r =>
          let y := (2*r:Int)+p.2%2-16
          let a := place g (p.2-y)
          if g.testBit (32*(y+16).toNat+p.1.toNat) && (a &&& unavailable) == 0
          then next (c+(j+1)) (a ||| b)
          else true) && next c b

def canon : Nat := 0x300780b41bc2a865a

def tint (b : Nat) (p : Point) : Bool :=
  if 0≤p.1 ∧ p.1<32 ∧ -40≤p.2 then b.testBit (cell p) else false

def north (b : Nat) (p : Point) (d : Direction) : Bool :=
  decide (d=.north ∧ (p.1=10 ∨ p.1=12)) &&
    (List.range 32).all fun i =>
      (List.range 11).all fun j =>
        tint b (p.1+(i:Int)+2-j,p.2+(i:Int)) == canon.testBit (11*i+j)

def east (b : Nat) (p : Point) (d : Direction) : Bool :=
  decide (d=.east ∧ p.1=9) &&
    (List.range 32).all fun i =>
      (List.range 11).all fun j =>
        tint b (p.1+(i:Int),p.2-(i:Int)-2+j) == canon.testBit (11*i+j)

def ready (b : Nat) (p : Point) (d : Direction) : Bool := north b p d || east b p d

def solid : Nat → Nat → Nat → Direction → Bool
  | 0, _, _, _ => false
  | f+1, b, j, d =>
    if j%32=0 then true
    else if 10≤j%32 ∧ ready b (unpack j) d=true then true
    else decide (j%32 < 19 ∧ 32 ≤ j) &&
      let e := turn (b.testBit (j-1)) d
      solid f (b ^^^ 2^(j-1)) (jump j e) e

def check (i : Nat) : Nat → Nat → Nat → Nat → Point → Direction → Bool
  | 0, _, _, _, _, _ => false
  | f+1, c, b, u, p, d =>
    if c=8 then solid 1500 b (slot p) d else
    if 7≤c ∧ ready b p d=true then true else
    if p.1 < 0 then accept c b
    else decide (p.1 < 18 ∧ -15 ≤ p.2 ∧ p.2 ≤ 24) &&
      attach i c b u p fun k a =>
        let e := turn (a.testBit (cell p)) d
        check i f k (a ^^^ 2^(cell p)) (u ||| 2^(cell p)) (move p e) e

def Passes (f c b u : Nat) (p : Point) (d : Direction) : Prop :=
  if c < 5 then ∀ i, i < 31 → check i f c b u p d = true
  else ∃ i, i < 31 ∧ check i f c b u p d = true

def Block (a n : Nat) : Prop :=
  ∀ i, a≤i → i<a+n → check i 1500 1 0 0 (0,0) .east = true

theorem unit {a : Nat} (h : check a 1500 1 0 0 (0,0) .east = true) :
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

end LangtonsAnt.FreshPieces.Octet
