import TiltView
import BarrierTree

/-!
# A pair of sloping apertures

The relative coordinates are x = advance and y = sum level.
At the pivot z (0 or 1) exactly seven heights are possible. Beyond it
any slope between zero and one is allowed: the aperture grows by one
height in each successive column. Up to the terminal x=8 this fits in
the existing 16-bit column index.
-/
namespace LangtonsAnt.Oblique.Wing
open WhiteBarrier

def pivot (o : Bool) : Int := if o then 1 else 0

def fits (o : Bool) (x y : Int) :=
  min x (pivot o) < y ∧ y ≤ max x (pivot o) + 7

instance (o : Bool) (x y : Int) : Decidable (fits o x y) := by
  unfold fits; infer_instance

def launches (o : Bool) : List Int := if o then [2,4,6,8] else [2,4,6]

def first (o : Bool) : Nat := if o then 2^240-1 else 0

def scan (o : Bool) (good : Nat → Bool) :
    Nat → Nat → Int → Int → Direction → Bool
  | 0, _, _, _, _ => false
  | fuel+1, b, x, y, d =>
    if ¬ fits o x y then true
    else if x < 0 then good b
    else if 8 ≤ x then false
    else
      let j := idx x y
      let e := turn (b.testBit j) d
      scan o good fuel (b ^^^ 2^j) (x + dx e) (y + dy e) e

def valid (o : Bool) (T : MaskTree) (b : Nat) :=
  (launches o).all fun y => scan o (fun a => T.has a) 100 b 0 y .east

def Safe (o : Bool) (good : Nat → Bool) :=
  good (first o) = true ∧ ∀ b, good b = true → ∀ y ∈ launches o,
    ∃ f, scan o good f b 0 y .east = true

theorem safe_of_tree {o : Bool} {T : MaskTree} (hz : T.has (first o) = true)
    (hc : T.all (valid o T) = true) : Safe o (fun a => T.has a) := by
  refine ⟨hz,?_⟩
  intro b hb y hy
  exact ⟨100, List.all_eq_true.mp (MaskTree.of_all hc hb) y hy⟩

end LangtonsAnt.Oblique.Wing
