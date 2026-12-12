import LangtonsAnt

/-!
# Lazy coalescence at a fresh cut

The eastern board is a disjoint union of tiny pieces in arbitrarily
separated vertical translates. During a launch the ant carries an
active piece. On a first black read in a passive piece, the checker
can adjoin that piece to the active one, increasing its cost. It need
not guess the position of any piece until this contact. The checker
allows extra contacts, and enforces a finite frame only for the active
fragment. A timeout or a read outside the frame fails.
-/

namespace LangtonsAnt.FreshPieces

abbrev Pool := Nat → List Nat

def place (g : Nat) (d : Int) : Nat :=
  (g % 2^160) <<< (8*(22+d).toNat)

def cell (p : Point) : Nat := 8*(p.2+32).toNat+p.1.toNat

def attachments (lib : Pool) (c b : Nat) (p : Point)
    (next : Nat → Nat → Bool) : Bool :=
  (c == 6 || b.testBit (cell p) ||
    (List.range (6-c)).all fun j =>
      (lib (j+1)).all fun g =>
        (List.range 10).all fun i =>
          let y := (2*i:Int)+p.2%2-10
          let a := place g (p.2-y)
          if g.testBit (8*(y+10).toNat+p.1.toNat) && (a &&& b) == 0 then next (c+(j+1)) (a ||| b)
          else true) && next c b

def reach (c : Nat) : Int :=
  if c ≤ 3 then (c:Int)-1 else if c = 4 then 5 else 7

def check (lib : Pool) (pick : Nat → Bool) : Nat → Nat → Nat → Point → Direction → Bool
  | 0, _, _, _, _ => false
  | fuel+1, c, b, p, d =>
    if p.1 < 0 then c == 6 || (lib c).any (fun g => b == place g 0)
    else decide (p.1 ≤ reach c ∧ -12 ≤ p.2 ∧ p.2 ≤ 12) &&
      attachments lib c b p fun k a =>
        if c < 5 ∧ 5 ≤ k ∧ pick a = false then true else
        let e := turn (a.testBit (cell p)) d
        check lib pick fuel k (a ^^^ 2^(cell p)) (move p e) e

/-- A memory-saving split of the exhaustive check. Until the first
attachment raising the active cost to five or more, *every* shard
must pass. At that attachment the new ink mask selects a unique shard. -/
def pick (i : Nat) (a : Nat) : Bool := decide (a%5=i)

def Passes (lib : Pool) (f c b : Nat) (p : Point) (d : Direction) : Prop :=
  if c < 5 then ∀ i, i < 5 → check lib (pick i) f c b p d = true
  else ∃ i, i < 5 ∧ check lib (pick i) f c b p d = true

end LangtonsAnt.FreshPieces
