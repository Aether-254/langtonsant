import LangtonsAnt

/-!
# A packed decision procedure for the 105-step sketch

The coordinate origin and orientation are constant. At remaining time
n, the position code is j = 64 y + x, with x = X+3−physical x and
y = physical y−Y+4. East and south decrement the respective indices.
Direction numbers 0,1,2,3 denote east, south, west, north.

Each two-bit tag records a board cell: 0 for an unqueried cell,
1 for known black, 2 for known white. An unqueried cell can be black
only in the original interior x≥4, y≥4. The checker returns true when
every admissible continuation has failed a necessary sketch condition.
-/
namespace LangtonsAnt.FinitePassage.Pulse

def tag (w j : Nat) : Nat :=
  Nat.land 3 (Nat.shiftRight w (Nat.mul 2 j))

def paint (w j v : Nat) : Nat :=
  Nat.xor w (Nat.shiftLeft (Nat.xor (tag w j) v) (Nat.mul 2 j))

def hop (j e : Nat) : Nat :=
  Nat.sub (Nat.add j (Nat.land 255 (Nat.shiftRight 0x8041003f (Nat.mul 8 e)))) 64

/-- The two attained walls and reachability of the next demanded peak.
At the beginning of a gap the latest arrival is exactly on its wall. -/
def gate (n j : Nat) : Bool :=
  let x := Nat.mod j 64
  let y := Nat.div j 64
  let k := Nat.mod (Nat.add n 20) 42
  let a := Nat.add 1 (Nat.div (Nat.add n 20) 42)
  bif Nat.ble k 20 then
    Nat.ble x (Nat.add a (Nat.div k 2)) && Nat.ble a x && Nat.ble a y &&
    (!(Nat.beq k 20) || Nat.beq y a)
  else
    let b := Nat.add a 1
    Nat.ble y (Nat.add b (Nat.div (Nat.sub k 21) 2)) && Nat.ble a x && Nat.ble b y &&
    (!(Nat.beq k 41) || Nat.beq x a)

def interior (j : Nat) : Bool :=
  Nat.ble 256 j && Nat.ble 4 (Nat.mod j 64)

def blocked (w j : Nat) : Bool :=
  !(Nat.beq (tag w j) 1) && (!(interior j) || !(Nat.beq (tag w j) 0))

def fork (n j d w : Nat) (next : Nat → Nat → Nat → Bool) : Bool :=
  !(gate n j) ||
    let r := Nat.mod (Nat.add d 1) 4
    let l := Nat.mod (Nat.add d 3) 4
    (Nat.beq (tag w j) 1 || next (hop j r) r (paint w j 1)) &&
    (blocked w j || next (hop j l) l (paint w j 2))

def scan : Nat → Nat → Nat → Nat → Bool
  | 0, j, _, _ => !(Nat.beq (Nat.div j 64) 1)
  | n+1, j, d, w => fork (n+1) j d w (scan n)

def launch (lag : Nat) : Bool := scan 105 (64*(4+lag)+3) 0 0

def Certified : Prop :=
  launch 0=true ∧ launch 2=true ∧ launch 4=true ∧
  launch 6=true ∧ launch 8=true ∧ launch 10=true

end LangtonsAnt.FinitePassage.Pulse
