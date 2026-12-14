import NotchSquareSound

/-!
## Lower-right crops: finite transition certificates

Two 3-row crops with west and north entrances, and a 7×6 rectangle
with only west entrances.  A table is a binary tree of offset bitsets.
Successor membership is checked by the kernel, not by an assumption
that the tables were generated correctly or contain all possible masks.

Inside, code `4 + 4 * index + direction` identifies the pose.  Code 0 is a
forbidden exit, 1 a permitted exit.  The byte lookup is checked separately
against `turn` and `move` for all cells, directions, and colors.
-/
namespace LangtonsAnt.VirginCorner.Gate
open LowBlack.Caps (table table_mem)

inductive Cover where
  | leaf (base bits : Nat)
  | fork (pivot : Nat) (left right : Cover)

def Cover.has : Cover → Nat → Bool
  | .leaf b field, m => decide (b ≤ m) && field.testBit (m-b)
  | .fork k l r, m => if m < k then l.has m else r.has m

def Holds (p : Nat → Bool) (c : Cover) : Prop :=
  ∀ m, c.has m = true → p m = true

theorem down {p : Nat → Bool} {l r : Cover} {k : Nat} (hl : Holds p l) (hr : Holds p r) :
    Holds p (.fork k l r) := by
  intro m h
  rw [Cover.has] at h
  split at h
  · exact hl m h
  · exact hr m h

theorem leaf {p : Nat → Bool} {base bits : Nat} (xs : List Nat)
    (h : table xs = bits) (hp : xs.all (fun i => p (base+i)) = true) :
    Holds p (.leaf base bits) := by
  intro m hm
  rw [Cover.has,Bool.and_eq_true,decide_eq_true_eq,← h,table_mem] at hm
  have := List.all_eq_true.mp hp _ hm.2
  rwa [Nat.add_sub_of_le hm.1] at this

inductive Box where
  | six | seven | short
  deriving DecidableEq, Repr

def width : Box → Nat | .six => 6 | .seven | .short => 7
def height : Box → Nat | .short => 6 | .six | .seven => 3

def Inside (b : Box) (p : Point) :=
  0 ≤ p.1 ∧ p.1 < (width b : Int) ∧ 0 ≤ p.2 ∧ p.2 < (height b : Int)
def Legal (b : Box) (p : Point) :=
  (0 ≤ p.2 → p.1 < (width b : Int)) ∧
  (0 ≤ p.1 → 0 ≤ p.2 ∧ (b = .short → p.2 < (height b : Int)))

instance (b : Box) (p : Point) : Decidable (Inside b p) := by unfold Inside; infer_instance
instance (b : Box) (p : Point) : Decidable (Legal b p) := by unfold Legal; infer_instance

def grid (b : Box) : List Point :=
  (List.range (width b)).flatMap fun (x : Nat) =>
    (List.range (height b)).map fun (y : Nat) => ((x : Int),(y : Int))

def entries (b : Box) : List (Point × Direction) :=
  ((List.range (height b)).map fun (y : Nat) => (((0,y) : Point),Direction.east)) ++
  (if b = .short then [] else
    ((List.range (width b)).map fun (x : Nat) => (((x,(height b : Int)-1) : Point),Direction.south)))

def idx (b : Box) (p : Point) := p.1.toNat * height b + p.2.toNat

def heading : Direction → Nat
  | .north => 0 | .east => 1 | .south => 2 | .west => 3

def tag (b : Box) (p : Point) (d : Direction) : Nat :=
  if ¬ Legal b p then 0 else if Inside b p then 4 + 4 * idx b p + heading d else 1

def codebook : Box → Nat
  | .six => 0x4601003f01463f004248003b48423b0000440037440037003a014933013a3349363c452f3c362f450038412b38002b412e013d27012e273d2a303923302a2339002c351f2c001f352201311b01221b311e242d17241e172d00202913200013291601250f01160f251218210b18120b2100141d071400071d0a011901010a0119060c15010c06011500081101080001110000000000000000
  | .seven => 0x5201004b01524b004e540047544e470000500043500043004601553f01463f554248513b48423b5100444d374400374d3a014933013a3349363c452f3c362f450038412b38002b412e013d27012e273d2a303923302a2339002c351f2c001f352201311b01221b311e242d17241e172d00202913200013291601250f01160f251218210b18120b2100141d071400071d0a011901010a0119060c15010c06011500081101080001110000000000000000
  | .short => 0xa600009300a69300a2a8008fa8a28f009ea4008ba49e8b009aa00087a09a8700969c00839c9683000098007f98007f008e00a97b008e7ba98a90a577908a77a5868ca1738c8673a182889d6f88826f9d7e84996b847e6b990080956780006795760091630076639172788d5f78725f8d6e74895b746e5b896a708557706a5785666c81536c66538100687d4f68004f7d5e00794b005e4b795a607547605a4775565c71435c56437152586d3f58523f6d4e54693b544e3b690050653750003765460061330046336142485d2f48422f5d3e44592b443e2b593a405527403a2755363c51233c36235100384d1f38001f4d2e00491b002e1b492a304517302a1745262c41132c26134122283d0f28220f3d1e24390b241e0b390020350720000735160031010016013112182d011812012d0e142901140e01290a102501100a0125060c21010c06012100081d010800011d0000000000000000

def jump (b : Box) (c : Nat) (black : Bool) :=
  (codebook b >>> (16*c + 8*black.toNat)) &&& 255

def walk (b : Box) (cover : Cover) : Nat → Nat → Nat → Bool
  | 0,m,c => c == 0 || (c == 1 && cover.has m)
  | n+1,m,c =>
    if c = 0 then true else if c = 1 then cover.has m else
      let i := (c-4)/4
      walk b cover n (m ^^^ 2^i) (jump b c (m.testBit i))

def cells (b : Box) (m : Nat) := (grid b).filter fun p => m.testBit (idx b p)

def terminal (b : Box) (m : Nat) : Bool :=
  if b = .short then !(cells b m).any (fun p => decide (p.1 = 6))
  else (cells b m).any (fun p => decide (p.1 + 3 < (width b : Int))) ||
      !(cells b m).any (fun p => decide (p.2 = 0)) || decide (4 ≤ (cells b m).length)

def tests (b : Box) (a : Int) (cover : Cover) (m : Nat) : Bool :=
  (entries b).all (fun e =>
    if axisParity ⟨blank.board,e.1,e.2⟩ = a then walk b cover 128 m (tag b e.1 e.2) else true)
  && terminal b m

def Verified (b : Box) (a : Int) (c : Cover) : Prop :=
  c.has 0 = true ∧ Holds (tests b a c) c

end LangtonsAnt.VirginCorner.Gate
