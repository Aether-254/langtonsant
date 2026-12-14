import FrontierGate

/-!
## Two local southeast gates for a sparse tip

A gate admits entries from the west or the north.  The two closed
sides are *local*: only a visit inside their southeast cone must respect
them.  This lets a small gate slide past marks that are sufficiently far
north or west.  The seven-by-three gate reuses the earlier checked cover.
-/
namespace LangtonsAnt.LowBlack.OuterCap
open VirginCorner.Gate (Cover Holds heading)

inductive Box where
  | tower | shelf
  deriving DecidableEq,Repr

def width : Box → Nat | .tower => 4 | .shelf => 7
def height : Box → Nat | .tower => 5 | .shelf => 3

def Inside (b : Box) (p : Point) :=
  0 ≤ p.1 ∧ p.1 < (width b : Int) ∧ 0 ≤ p.2 ∧ p.2 < (height b : Int)
def Legal (b : Box) (p : Point) :=
  0 ≤ p.1 → p.2 < (height b : Int) → p.1 < (width b : Int) ∧ 0 ≤ p.2

instance (b : Box) (p : Point) : Decidable (Inside b p) := by unfold Inside;infer_instance
instance (b : Box) (p : Point) : Decidable (Legal b p) := by unfold Legal;infer_instance

def grid (b : Box) : List Point :=
  (List.range (width b)).flatMap fun (x : Nat) =>
    (List.range (height b)).map fun (y : Nat) => ((x : Int),(y : Int))

def entries (b : Box) : List (Point × Direction) :=
  ((List.range (height b)).map fun (y : Nat) => (((0,y) : Point),Direction.east)) ++
  ((List.range (width b)).map fun (x : Nat) => (((x,(height b : Int)-1) : Point),Direction.south))

def idx (b : Box) (p : Point) := p.1.toNat * height b + p.2.toNat

def tag (b : Box) (p : Point) (d : Direction) : Nat :=
  if ¬ Legal b p then 0 else if Inside b p then 4 + 4 * idx b p + heading d else 1

def codebook : Box → Nat
  | .tower => 0x4e01003f014e3f004a50003b504a3b00464c00374c46370042480033484233000044002f44002f003a01512b013a2b51363c4d273c36274d32384923383223492e34451f342e1f450030411b30001b4126013d170126173d22283913282213391e24350f241e0f351a20310b201a0b31001c2d071c00072d12012901011201290e142501140e01250a102101100a0121060c1d010c06011d00081901080001190000000000000000
  | .shelf => VirginCorner.Gate.codebook .seven

def jump (b : Box) (c : Nat) (black : Bool) :=
  (codebook b >>> (16*c + 8*black.toNat)) &&& 255

def walk (b : Box) (cover : Cover) : Nat → Nat → Nat → Bool
  | 0,m,c => c == 0 || (c == 1 && cover.has m)
  | n+1,m,c =>
    if c = 0 then true else if c = 1 then cover.has m else
      let i := (c-4)/4
      walk b cover n (m ^^^ 2^i) (jump b c (m.testBit i))

def tests (b : Box) (cover : Cover) (m : Nat) : Bool :=
  (entries b).all (fun e =>
    if axisParity ⟨blank.board,e.1,e.2⟩ = 0 then walk b cover 128 m (tag b e.1 e.2) else true)

def Verified (b : Box) (c : Cover) : Prop := c.has 0 = true ∧ Holds (tests b c) c

end LangtonsAnt.LowBlack.OuterCap
