import FourteenSeed

/-!
# The canonical phase-two first-read table

The word is checked for one block only. At every point needed by the
standard live-mask criterion, either the desired color is its first
read in the block or the point is untouched and is inherited from
the next displaced block. This is a recurrence, not an assumption
that the initial configuration was blank.
-/
namespace LangtonsAnt.Pigment.Seal
open Fourteen
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def hue (i : Nat) : Bool := certifiedColor (i+2)

def puppet : Nat → Point × Direction
  | 0 => ((0,0),.east)
  | n+1 =>
    let z := puppet n
    let d := turn (hue n) z.2
    (move z.1 d,d)

def offset (i j : Nat) : Point := (i,(j:Int)-2-i)

def first (p : Point) : Nat → Option Bool
  | 0 => none
  | n+1 => match first p n with
    | some c => some c
    | none => if (puppet n).1=p then some (hue n) else none

def rowOK (i j : Nat) : Bool :=
  match first (offset i j) 104 with
  | some c => c == (seedColumn i).testBit j
  | none => decide (seedStart j+2≤i) &&
      ((seedColumn (i-2)).testBit j == (seedColumn i).testBit j)

/-- Pairs are eastward displacement and diagonal weight level,
not ordinary Cartesian coordinates. -/
def dots : List (Nat × Nat) :=
  [(0,1),(0,3),(0,4),(1,4),(1,6),(2,4),(2,5),(2,6),(2,7),
   (3,5),(3,7),(4,7),(4,8),(5,9)]

theorem puppet_table :
    puppet 104=((2,-2),.east) ∧ (∀ i : Fin 104, (puppet i.val).1.1<8) ∧
    (∀ j : Fin 11, seedStart j.val≤6) := by
  decide +kernel

theorem dots_table :
    dots.length=14 ∧ dots.Nodup ∧
    (∀ d∈dots, d.1<6 ∧ d.2≤10 ∧ seedStart d.2≤d.1) ∧
    (∀ i : Fin 6, ∀ j : Fin 11,
      (i.val,j.val)∈dots ↔ seedStart j.val≤i.val ∧ (seedColumn i.val).testBit j.val=true) := by
  decide +kernel

theorem row_table :
    ∀ i : Fin 8, ∀ j : Fin 11, seedStart j.val≤i.val → rowOK i.val j.val=true := by
  decide +kernel

#print axioms puppet_table
#print axioms dots_table
#print axioms row_table
end LangtonsAnt.Pigment.Seal
