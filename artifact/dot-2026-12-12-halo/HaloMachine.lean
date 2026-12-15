import EightMachine
import HaloPool

/-!
# Three-column flights: a short-period exclusion checker

Every launch recovers the initial active ink `a` as it discovers
passive pieces. Eight probes suffice to refute otherwise viable
period-end poses. In the partial mode a probe must also demonstrate
that the unknown passive set cannot affect either bit.

Contacts first reaching cost seven are checked in separate, exhaustive
batches indexed by the early contact site and the incoming card. All
other contacts need only cards of costs one through five. Cost twelve
makes the remainder deterministic. At that point horizontal arrivals
can be processed two steps at a time.
-/

namespace LangtonsAnt.FreshPieces.Halo

def bits (g : Nat) := g / 32768
def first (g : Nat) := g % 32
def second (g : Nat) := (g/32) % 32
def third (g : Nat) := (g/1024) % 32

def Stored (k g : Nat) : Prop :=
  g ∈ bin k (bits g % cardCount k) ∧ (k≤5 → g ∈ plain k)

def accept (c b q v w : Nat) : Bool :=
  let d := Eight.shiftOf b
  let a := b >>> (16*(54+d).toNat)
  decide (-54≤d) && b == Eight.place a d &&
    (bin c (a % cardCount c)).any fun g =>
      bits g == a && decide (first g ≤ q ∧ second g ≤ v ∧ third g ≤ w) &&
      (decide (5<c) || (plain c).contains g)

def probes : List Point := [(2,-1),(0,-1),(1,1),(2,1),(1,0),(4,0),(3,-5),(1,2)]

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


def code (c q v w : Nat) : Nat := 807403776*c+270532609*q+2097280*v+16384*w
def pack (c q v w : Nat) : Nat := 3811380399+code c q v w
def over (z : Nat) : Bool := (z &&& 17315143744) != 0
def renew (z j : Nat) : Direction → Nat
  | .east => if j%16=1 then z+270532609 else if j%16=2 then z+2097280 else if j%16=3 then z+16384 else z
  | _ => z

def blend (c b u a z j k g : Nat) (next : Nat → Nat → Nat → Nat → Bool) : Bool :=
  (Eight.rows k (↑(j%16-1)) (↑(j/16%2))).all fun r =>
    let y := 2*r+j/16%2
    let x := (bits g % 2^320) <<< (16*(j/16-y))
    if (bits g).testBit (16*y+(j%16-1)) && (x &&& (b ||| u)) == 0
    then next (c+k) (x ||| b) (x ||| a) (z+code k (first g) (second g) (third g))
    else true

def enrolled (s : Site) : Bool := (gate s.c s.idx).contains s

def attach (f c b u a z j d : Nat)
    (next : Nat → Nat → Nat → Nat → Bool) : Bool :=
  let unavailable := b ||| u
  ((Nat.ble 9 c && Nat.ble 13 (c+j%16)) || unavailable.testBit (j-1) ||
    ((Nat.ble 7 c || enrolled ⟨f,c,b,u,a,z,j,d⟩) &&
    (List.range (if c < 7 then 6-c else 12-c)).all fun l =>
      (plain (l+1)).all fun g => blend c b u a z j (l+1) g next)) &&
    next c b a z

def ew (e : Nat) : Direction := if e=1 then .east else .west

def lane : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,b,a,_,j,e => permit true 0 b 0 a (indexPoint j) (ew e)
  | f+1,b,a,z,j,e =>
    (Nat.ble 4 f || permit true (2*(f+1)) b 0 a (indexPoint j) (ew e)) &&
    if Nat.beq (Nat.mod j 16) 0 || !(Nat.beq (Nat.land z 17315143744) 0) then true
    else Nat.ble (Nat.mod j 16) 13 && Nat.ble 32 j &&
      let v := Nat.land 1 (Nat.xor (Nat.shiftRight b (Nat.sub j 1)) e)
      let r := Nat.sub (Nat.add j 16) (Nat.mul 32 v)
      let e' := Nat.land 1 (Nat.xor (Nat.shiftRight b (Nat.sub r 1)) (Nat.sub 1 v))
      let x := Nat.sub (Nat.add r (Nat.mul 2 e')) 1
      let z' := Nat.add z (Nat.mul e' (Nat.land 4294967295 (Nat.shiftRight 1298074253321695479970900652064768 (Nat.mul 32 (Nat.mod j 16)))))
      let b' := Nat.xor (Nat.xor b (Nat.shiftLeft 1 (Nat.sub j 1))) (Nat.shiftLeft 1 (Nat.sub r 1))
      lane f b' a z' x e'

def solid (f b a z j : Nat) (d : Direction) : Bool :=
  match d with
  | .east => lane (f/2) b a z j 1
  | .west => lane (f/2) b a z j 0
  | _ =>
    if over z || j%16==0 then true
    else Nat.ble (j%16) 13 && Nat.ble 16 j &&
      let e := turn (b.testBit (j-1)) d
      lane (f/2) (b ^^^ 2^(j-1)) a (renew z j e) (Eight.jump j e) (if e=.east then 1 else 0)

def dir : Direction → Nat
  | .north => 0
  | .east => 1
  | .south => 2
  | .west => 3

def decDir : Nat → Direction
  | 0 => .north
  | 1 => .east
  | 2 => .south
  | _ => .west

def orient (b j d : Nat) : Nat :=
  Nat.mod (Nat.add (Nat.add d 1) (Nat.mul 2 (Nat.land 1 (Nat.shiftRight b (Nat.sub j 1))))) 4

def hop (j e : Nat) : Nat :=
  Nat.sub (Nat.add j (Nat.land 255 (Nat.shiftRight 0x0f001120 (Nat.mul 8 e)))) 16

def chargeOn (z j e : Nat) : Nat :=
  bif Nat.beq e 1 then
      Nat.add z (Nat.land 4294967295 (Nat.shiftRight 1298074253321695479970900652064768 (Nat.mul 32 (Nat.mod j 16))))
  else z

def walk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,b,u,a,_,j,d => permit false 0 b u a (indexPoint j) (decDir d)
  | f+1,c,b,u,a,z,j,d =>
    bif Nat.beq c 12 then solid (f+1) b a z j (decDir d) else
    (Nat.ble 8 f || permit false (f+1) b u a (indexPoint j) (decDir d)) &&
    bif Nat.beq (Nat.land z 17315143744) 0 then
      bif Nat.beq (Nat.mod j 16) 0 then
        over (z+1080050049) || accept c b (z%128-47) ((z/128)%128-25-2*c) ((z/16384)%128-52)
      else Nat.ble (Nat.mod j 16) 13 && Nat.ble 640 j && Nat.ble j 1423 &&
        attach f c b u a z j d fun k x a' z' =>
          let e := orient x j d
          let p := Nat.shiftLeft 1 (Nat.sub j 1)
          walk f k (Nat.xor x p) (Nat.lor u p) a' (chargeOn z' j e) (hop j e) e
    else true

def after (f u j d k x a z : Nat) : Bool :=
  let e := orient x j d
  let p := Nat.shiftLeft 1 (Nat.sub j 1)
  walk f k (Nat.xor x p) (Nat.lor u p) a (chargeOn z j e) (hop j e) e

def delayed (s : Site) (k g : Nat) : Bool :=
  blend s.c s.b s.u s.a s.z s.j k g (after s.f s.u s.j s.d)

def task (c k n : Nat) : Bool :=
  (gate c (n/cardCount k)).all fun s =>
    (bin k (n%cardCount k)).all fun g => delayed s k g

def segment (c k a n : Nat) : Bool :=
  (List.range n).all fun i => task c k (a+i)

def Block (c k a n : Nat) : Prop :=
  ∀ i, a≤i → i<a+n → task c k i = true

theorem unit {c k a n : Nat} (h : segment c k a n = true) :
    Block c k a n := by
  intro i hi hi'
  have he := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  rwa [show a+(i-a)=i by omega] at he

theorem join {c k a b m n : Nat} (l : Block c k a m) (r : Block c k b n)
    (hab : a+m=b := by rfl) : Block c k a (m+n) := by
  intro i hi hi'
  by_cases h : i<b
  · exact l i hi (by omega)
  · exact r i (by omega) (by omega)

def Complete : Prop :=
  ∀ c k, 1 ≤ c → c ≤ 6 → 7 ≤ c+k → c+k ≤ 12 →
    Block c k 0 (siteCount c * cardCount k)

def Certificate : Prop := Complete ∧ walk 146 1 0 0 0 (pack 1 0 0 0) 1025 1 = true

end LangtonsAnt.FreshPieces.Halo
