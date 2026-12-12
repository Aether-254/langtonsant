import TiltView
import BarrierTree

/-!
# Exact three-to-one oblique aperture

Relative coordinates are x = advance and y = level. Nonnegative
columns x < 9 fit in the sixteen-bit column encoding. The fresh
region is white for east-facing and black for south-facing views.
-/
namespace LangtonsAnt.Oblique.Triple
open WhiteBarrier

def pivot (o : Bool) : Int := if o then 3 else 0

def fits (o : Bool) (x y : Int) :=
  pivot o ≤ 3*y-2*x ∧ 3*y-2*x ≤ pivot o + 24

instance (o : Bool) (x y : Int) : Decidable (fits o x y) := by
  unfold fits; infer_instance

def launches (_o : Bool) : List Int := [2,4,6,8]

def first (o : Bool) : Nat := if o then 2^240-1 else 0

def scan (o : Bool) (good : Nat → Bool) :
    Nat → Nat → Int → Int → Direction → Bool
  | 0, _, _, _, _ => false
  | fuel+1, b, x, y, d =>
    if ¬ fits o x y then true
    else if x < 0 then good b
    else if 9 ≤ x then false
    else
      let j := idx x y
      let e := turn (b.testBit j) d
      scan o good fuel (b ^^^ 2^j) (x + dx e) (y + dy e) e

def valid (o : Bool) (T : MaskTree) (b : Nat) :=
  (launches o).all fun y => scan o (fun a => T.has a) 200 b 0 y .east

def Safe (o : Bool) (good : Nat → Bool) :=
  good (first o) = true ∧ ∀ b, good b = true → ∀ y ∈ launches o,
    ∃ f, scan o good f b 0 y .east = true

theorem safe_of_tree {o : Bool} {T : MaskTree} (hz : T.has (first o) = true)
    (hc : T.all (valid o T) = true) : Safe o (fun a => T.has a) := by
  refine ⟨hz,?_⟩
  intro b hb y hy
  exact ⟨200, List.all_eq_true.mp (MaskTree.of_all hc hb) y hy⟩

end LangtonsAnt.Oblique.Triple
