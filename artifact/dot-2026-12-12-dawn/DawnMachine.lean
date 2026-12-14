import EightMachine
import DawnPool

/-!
# Three-column flights: a short-period exclusion checker

Every launch recovers the initial active ink `a` as it discovers
passive pieces. Only six probes are needed to refute otherwise viable
period-end poses. In the partial mode a probe must also demonstrate
that the unknown passive set cannot affect either bit.
-/

namespace LangtonsAnt.FreshPieces.Dawn

def bits (g : Nat) := g / 32768
def first (g : Nat) := g % 32
def second (g : Nat) := (g/32) % 32
def third (g : Nat) := (g/1024) % 32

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
  | 10 => table10
  | _ => fun _ => []

def Stored (k g : Nat) : Prop :=
  g ∈ bin k (bits g % 251) ∧ (k≤5 → g ∈ plain k)

def accept (c b q v w : Nat) : Bool :=
  let d := Eight.shiftOf b
  let a := b >>> (16*(54+d).toNat)
  decide (-54≤d) && b == Eight.place a d &&
    (bin c (a % 251)).any fun g =>
      bits g == a && decide (first g ≤ q ∧ second g ≤ v ∧ third g ≤ w) &&
      (decide (5<c) || (plain c).contains g)

def stamp (b : Nat) (p : Point) : Nat := b + 3*Eight.cell p

def tag (b g : Nat) (p : Point) := (stamp b p + bits g)%251

def options (i c k b : Nat) (p : Point) : List Nat :=
  if c<6 ∧ 6≤c+k then bin k ((i+251-stamp b p%251)%251) else plain k

def attach (i c b u a q v w : Nat) (p : Point)
    (next : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  let unavailable := b ||| u
  (unavailable.testBit (Eight.cell p) ||
    (List.range (11-c)).all fun j =>
      (options i c (j+1) b p).all fun g =>
        (Eight.rows (j+1) p.1 (p.2%2)).all fun r =>
          let y := (2*r:Int)+p.2%2-10
          let x := Eight.place (bits g) (p.2-y)
          if (bits g).testBit (16*(y+10).toNat+p.1.toNat) && (x &&& unavailable) == 0
          then next (c+(j+1)) (x ||| b) (x ||| a) (q+first g) (v+second g) (w+third g)
          else true) && next c b a q v w

def bump (h : Int) (v : Nat) (p q : Point) : Nat :=
  if p.1 < h ∧ h ≤ q.1 then v+1 else v

def probes : List Point := [(1,0),(4,1),(0,0),(0,2),(2,-2),(2,4)]

def permit (full : Bool) (f b u a : Nat) (p : Point) (d : Direction) : Bool :=
  if f=8 ∨ f=4 ∨ f=0 then
    if p.1=3 ∧ d=.east ∧ -3≤p.2 ∧ p.2≤3 then
      probes.any fun r =>
        let i := Eight.cell r
        let j := Eight.cell (r.1+3,r.2+p.2)
        decide (0≤r.1 ∧ r.1<13 ∧ -20≤r.2) &&
          (full || (u.testBit i && (b ||| u).testBit j)) &&
          (a.testBit i != b.testBit j)
    else true
  else true

def indexPoint (j : Nat) : Point := ((j%16:Nat)-(1:Int),(j/16:Nat)-(64:Int))

def solid : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Direction → Bool
  | 0, b, a, _, _, _, j, d => permit true 0 b 0 a (indexPoint j) d
  | f+1, b, a, q, v, w, j, d =>
    permit true (f+1) b 0 a (indexPoint j) d &&
    if 13<q ∨ 12<v ∨ 24<q+v ∨ 10<w ∨ j%16=0 then true
    else decide (j%16 < 14 ∧ 16 ≤ j) &&
      let e := turn (b.testBit (j-1)) d
      let r := Eight.jump j e
      let q' := if j%16=1 ∧ r%16=2 then q+1 else q
      let v' := if j%16=2 ∧ r%16=3 then v+1 else v
      let w' := if j%16=3 ∧ r%16=4 then w+1 else w
      solid f (b ^^^ 2^(j-1)) a q' v' w' r e

def check (i : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Point → Direction → Bool
  | 0, _, b, u, a, _, _, _, p, d => permit false 0 b u a p d
  | f+1, c, b, u, a, q, v, w, p, d =>
    if c=11 then solid (f+1) b a q v w (Eight.slot p) d else
    permit false (f+1) b u a p d &&
    if 13<q ∨ 34<2*c+v ∨ 35<c+q+v ∨ 10<w then true else
    if p.1 < 0 then
      if 12<q ∨ 31<2*c+v ∨ 32<c+q+v ∨ 9<w then true else accept c b q v w
    else decide (p.1 < 13 ∧ -24 ≤ p.2 ∧ p.2 ≤ 24) &&
      attach i c b u a q v w p fun k x a' q' v' w' =>
        let e := turn (x.testBit (Eight.cell p)) d
        let r := move p e
        check i f k (x ^^^ 2^(Eight.cell p)) (u ||| 2^(Eight.cell p)) a'
          (bump 1 q' p r) (bump 2 v' p r) (bump 3 w' p r) r e

def Passes (f c b u a q v w : Nat) (p : Point) (d : Direction) : Prop :=
  if c < 6 then ∀ i, i < 251 → check i f c b u a q v w p d = true
  else ∃ i, i < 251 ∧ check i f c b u a q v w p d = true

def Block (a n : Nat) : Prop :=
  ∀ i, a≤i → i<a+n → check i 134 1 0 0 0 0 0 0 (0,0) .east = true

theorem unit {a : Nat} (h : check a 134 1 0 0 0 0 0 0 (0,0) .east = true) :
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

end LangtonsAnt.FreshPieces.Dawn
