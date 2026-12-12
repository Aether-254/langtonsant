import OctetMachine

/-!
# Reusable multi-entry cluster search

The 32-column active alphabet here is the one from the octet packet.
A launch now starts at relative height 16 to leave space for a passive
piece encoded in 34 rows. The actual heights of the pieces are unbounded.
Checks are parametric in the budget, observation distance and table.
-/

namespace LangtonsAnt.FreshPieces.Cluster
open Octet (cell slot jump unpack canon tint)

structure Plan where
  budget : Nat
  reach : Nat
  buckets : Nat
  fuel : Nat
  plain : Nat → List Nat
  bin : Nat → Nat → List Nat

def place (g : Nat) (d : Int) : Nat :=
  (g % 2^1088) <<< (32*(24+d).toNat)

def shiftOf (b : Nat) : Int := (2*(b.log2/64):Nat) - (56:Int)

def Stored (R : Plan) (k g : Nat) : Prop :=
  g ∈ R.bin k (g % R.buckets) ∧ (k≤5 → g ∈ R.plain k)

def accept (R : Plan) (c b : Nat) : Bool :=
  let d := shiftOf b
  let g := b >>> (32*(24+d).toNat)
  decide (-24≤d) && b == place g d &&
    (R.bin c (g % R.buckets)).contains g && (decide (5<c) || (R.plain c).contains g)

def rows (k : Nat) (x y : Int) : List Nat :=
  if k=1 then
    if x=0 then [if y=0 then 16 else 15] else []
  else if k=2 then
    if x=0 then [if y=0 then 16 else 15] else if x=1 then [16] else []
  else if k=3 then
    if x=0 then [if y=0 then 16 else 14]
    else if x=1 then [if y=0 then 15 else 16]
    else if x=2 then [if y=0 then 16 else 15]
    else []
  else if k=4 then
    if x=0 then (if y=0 then [12,14,15,16] else [13,14,15])
    else if x=1 then (if y=0 then [14,15,16] else [11,13,14,15,16])
    else if x=2 then (if y=0 then [13,15,16] else [11,12,14,15])
    else if x=3 then (if y=0 then [12,14,15] else [12,15])
    else if x=4 then (if y=0 then [13,15] else [12,14])
    else []
  else if k=5 then
    if x≤4 then [9,10,11,12,13,14,15,16]
    else if x=5 then [10,13,15,16]
    else if x=6 then [11,13,14,16]
    else if x=7 then [12,13,15]
    else []
  else List.range 17

def lowTest (R : Plan) : Bool :=
  (List.range 5).all fun j =>
    (R.plain (j+1)).all fun g =>
      (List.range 32).all fun x =>
        (List.range 2).all fun e =>
          (List.range 17).all fun i =>
            !g.testBit (32*(2*i+e)+x) || (rows (j+1) x e).contains i

structure Valid (R : Plan) : Prop where
  small : R.budget ≤ 10
  reach : R.reach ≤ 30
  pos : 0 < R.buckets
  low : lowTest R = true

def stamp (b : Nat) (p : Point) : Nat := 6*b + 5*cell p
def tag (R : Plan) (b g : Nat) (p : Point) := (stamp b p + g)%R.buckets

def options (R : Plan) (i c k b : Nat) (p : Point) : List Nat :=
  if c<5 ∧ 5≤c+k then R.bin k ((i+R.buckets-stamp b p%R.buckets)%R.buckets) else R.plain k

def attach (R : Plan) (i c b u : Nat) (p : Point) (next : Nat → Nat → Bool) : Bool :=
  let unavailable := b ||| u
  (decide (3 ≤ p.1 ∧ R.budget ≤ c+3) || unavailable.testBit (cell p) ||
    (List.range (R.budget-c)).all fun j =>
      (options R i c (j+1) b p).all fun g =>
        (rows (j+1) p.1 (p.2%2)).all fun r =>
          let y := (2*r:Int)+p.2%2-16
          let a := place g (p.2-y)
          if g.testBit (32*(y+16).toNat+p.1.toNat) && (a &&& unavailable) == 0
          then next (c+(j+1)) (a ||| b)
          else true) && next c b

def north (b : Nat) (p : Point) (d : Direction) : Bool :=
  decide (d=.north ∧ 11≤p.1) &&
    (List.range 32).all fun i =>
      (List.range 11).all fun j =>
        tint b (p.1+(i:Int)+2-j,p.2+(i:Int)) == canon.testBit (11*i+j)

def east (b : Nat) (p : Point) (d : Direction) : Bool :=
  decide (d=.east ∧ 8≤p.1) &&
    (List.range 32).all fun i =>
      (List.range 11).all fun j =>
        tint b (p.1+(i:Int),p.2-(i:Int)-2+j) == canon.testBit (11*i+j)

def ready (b : Nat) (p : Point) (d : Direction) : Bool := north b p d || east b p d

def gate (b j : Nat) : Direction → Bool
  | .north => decide (12≤j%32) && b.testBit j && b.testBit (j-2) &&
      b.testBit (j-3) && b.testBit (j-5)
  | .east => decide (9≤j%32) && b.testBit (j-33) && b.testBit (j+31) &&
      b.testBit (j+63) && b.testBit (j+127)
  | _ => false

def solid (reach : Nat) : Nat → Nat → Nat → Direction → Bool
  | 0, _, _, _ => false
  | f+1, b, j, d =>
    if j%32=0 then true
    else if gate b j d=true ∧ ready b (unpack j) d=true then true
    else decide (j%32 ≤ reach ∧ 32 ≤ j) &&
      let e := turn (b.testBit (j-1)) d
      solid reach f (b ^^^ 2^(j-1)) (jump j e) e

def check (R : Plan) (i : Nat) : Nat → Nat → Nat → Nat → Point → Direction → Bool
  | 0, _, _, _, _, _ => false
  | f+1, c, b, u, p, d =>
    if c=R.budget then solid R.reach R.fuel b (slot p) d else
    if 7≤c ∧ ready b p d=true then true else
    if p.1 < 0 then accept R c b
    else decide (p.1 < (R.reach:Int) ∧ -7 ≤ p.2 ∧ p.2 ≤ 48) &&
      attach R i c b u p fun k a =>
        let e := turn (a.testBit (cell p)) d
        check R i f k (a ^^^ 2^(cell p)) (u ||| 2^(cell p)) (move p e) e

def Passes (R : Plan) (f c b u : Nat) (p : Point) (d : Direction) : Prop :=
  if c < 5 then ∀ i, i < R.buckets → check R i f c b u p d = true
  else ∃ i, i < R.buckets ∧ check R i f c b u p d = true

def Block (R : Plan) (a n : Nat) : Prop :=
  ∀ i, a≤i → i<a+n → check R i R.fuel 1 0 0 (0,16) .east = true

theorem unit {R : Plan} {a : Nat}
    (h : check R a R.fuel 1 0 0 (0,16) .east = true) :
    Block R a 1 := by
  intro i hi hi'
  have : i=a := by omega
  exact this.symm ▸ h

theorem join {R : Plan} {a b m n : Nat} (l : Block R a m) (r : Block R b n)
    (hab : a+m=b := by rfl) : Block R a (m+n) := by
  intro i hi hi'
  by_cases h : i<b
  · exact l i hi (by omega)
  · exact r i (by omega) (by omega)

end LangtonsAnt.FreshPieces.Cluster
