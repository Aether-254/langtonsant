import OuterTowerData
import FrontierSevenData

/-!
## Check a small translated window excluding a putative sparse tip

The upper point of a flank is rotated into the last row or column of
a southeast-facing 7×7 square.  One additional six-line margin, on
the side indicated by b, is known to be restored.  Every proposed
triple, including repeated points, comes with a byte that selects
a translated 4×5 or 7×3 crop.  The byte is a hint: the parity, walls
and failure of terminal membership are all checked.
-/
namespace LangtonsAnt.LowBlack.OuterCap
open VirginCorner

def spanX (b : Bool) : Int := if b then 12 else 6
def spanY (b : Bool) : Int := if b then 7 else 13
def scope (b : Bool) (p : Point) : Prop := -spanX b ≤ p.1 ∧ p.2 < spanY b
def small (p : Point) : Prop := -6 ≤ p.1 ∧ p.1 ≤ 0 ∧ 0 ≤ p.2 ∧ p.2 < 7
def atTip (b : Bool) (p : Point) := if b then p.2 = 0 else p.1 = 0
def first (b : Bool) (x : Nat) : Point := if b then (-(x : Int),0) else (0,x)
def other (y : Nat) : Point := (-((y%7 : Nat) : Int),((y/7 : Nat) : Int))

structure Window where
  shape : Box
  shift : Point

def unpack (n : Nat) : Window :=
  if n < 117 then ⟨.shelf,((n%13 : Nat),2-((n/13 : Nat) : Int))⟩
  else ⟨.tower,(((n-117)%10 : Nat),4-(((n-117)/10 : Nat) : Int))⟩

def cover : Box → Gate.Cover
  | .tower => Tower.masks
  | .shelf => Gate.Seven.masks

def point (w : Window) (p : Point) := addPoint w.shift p

def compatible (b : Bool) (a : Int) (w : Window) : Prop :=
  w.shift.1 ≤ spanX b ∧ (height w.shape : Int) - w.shift.2 ≤ spanY b ∧
    (a + weight w.shift) % 2 = 0

instance (b : Bool) (a : Int) (w : Window) : Decidable (compatible b a w) := by
  unfold compatible;infer_instance

def paint (w : Window) (p : Point) : Nat :=
  if Inside w.shape (point w p) then 2^idx w.shape (point w p) else 0

def image (w : Window) (p q r : Point) := paint w p ||| paint w q ||| paint w r

def reject (b : Bool) (a : Int) (w : Window) (p q r : Point) : Bool :=
  decide (compatible b a w) &&
  decide (Legal w.shape (point w p)) && decide (Legal w.shape (point w q)) &&
  decide (Legal w.shape (point w r)) &&
  !(cover w.shape).has (image w p q r)

def choice (codes y z : Nat) := unpack ((codes >>> (8*(49*y+z))) &&& 255)

def inspect (b : Bool) (a : Int) (x codes y z : Nat) : Bool :=
  reject b a (choice codes y z) (first b x) (other y) (other z)

def Checked (b : Bool) (a : Int) (x codes : Nat) :=
  (List.range 49).all (fun y => (List.range 49).all (inspect b a x codes y)) = true

instance (b : Bool) (a : Int) (x codes : Nat) : Decidable (Checked b a x codes) := by
  unfold Checked;infer_instance

end LangtonsAnt.LowBlack.OuterCap
