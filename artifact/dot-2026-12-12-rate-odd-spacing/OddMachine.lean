import PulseMachine

/-!
# A parametric five-gap packed checker, sharing the pulse tags and moves.
-/
namespace LangtonsAnt.FinitePassage.Pulse.Odd

/-- k positive ticks remain in a gap whose final arrival must be south.
The x,y coordinates are X+3−pos.x, pos.y−Y+4. -/
def down (q k a x y : Nat) : Bool :=
  let b := Nat.add a 1
  Nat.ble y (Nat.add b (Nat.div (Nat.sub k 1) 2)) && Nat.ble a x && Nat.ble b y &&
    (!(Nat.beq k q) || Nat.beq x a)

/-- Dual eastern arrival. -/
def across (q k a x y : Nat) : Bool :=
  Nat.ble x (Nat.add a (Nat.div (Nat.sub k 1) 2)) && Nat.ble a x && Nat.ble a y &&
    (!(Nat.beq k q) || Nat.beq y a)

/-- n counts down from 5*q to 1. No guessing on known cells. -/
def gate (q n j : Nat) : Bool :=
  let x := Nat.mod j 64
  let y := Nat.div j 64
  bif Nat.ble n q then down q n 1 x y
  else bif Nat.ble n (Nat.mul 2 q) then across q (Nat.sub n q) 2 x y
  else bif Nat.ble n (Nat.mul 3 q) then down q (Nat.sub n (Nat.mul 2 q)) 2 x y
  else bif Nat.ble n (Nat.mul 4 q) then across q (Nat.sub n (Nat.mul 3 q)) 3 x y
  else down q (Nat.sub n (Nat.mul 4 q)) 3 x y

def fork (q n j d w : Nat) (next : Nat → Nat → Nat → Bool) : Bool :=
  !(gate q n j) ||
    let r := Nat.mod (Nat.add d 1) 4
    let l := Nat.mod (Nat.add d 3) 4
    (Nat.beq (tag w j) 1 || next (hop j r) r (paint w j 1)) &&
    (blocked w j || next (hop j l) l (paint w j 2))

def scan (q : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, j, _, _ => !(Nat.beq (Nat.div j 64) 1)
  | n+1, j, d, w => fork q (n+1) j d w (scan q n)


def launch (q lag : Nat) : Bool := scan q (5*q) (64*(4+lag)+3) 0 0

/-- An explicit kernel-checkable obligation. Failure of a check need not
mean a physical realization exists; only the implication is used. -/
def Certified (q : Nat) : Prop :=
  ∀ lag≤q/2, lag%2=q/2%2 → launch q lag=true

end LangtonsAnt.FinitePassage.Pulse.Odd

#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.Certified
