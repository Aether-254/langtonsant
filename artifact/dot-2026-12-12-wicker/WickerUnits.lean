import WickerSwap
import LoomForm

/-!
# Eight-bit units of the three-arm family

The return arm reverses the order of its addresses, not the order
of the letters within a unit.
-/
namespace LangtonsAnt.Pigment.Wicker
open Loom
set_option maxHeartbeats 900000
variable {xs ys : List Bool} {x : Bool} {i j m : Nat}

abbrev Feed := Nat → Bool
def cells (m : Nat) (f : Feed) := (List.range m).map f

theorem cells_len (m : Nat) (f : Feed) : (cells m f).length=m := by simp [cells]

theorem cells_at (f : Feed) (a : i<m) : bit (cells m f) i=f i := by
  rw [bit,cells,List.getElem?_map,List.getElem?_range a]
  rfl

theorem coordinate (h : Quilt.Fits xs ys) (a : i<xs.length) :
    bit xs i=true → bit ys i=true := by
  induction xs generalizing ys i with
  | nil => simp at a
  | cons u xs ih =>
    cases ys with
    | nil => contradiction
    | cons v ys =>
      rw [Quilt.Fits] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 (i:=i) (by simpa using a)

theorem first (a : i<xs.length) (ys : List Bool) : bit (xs++ys) i=bit xs i := by
  rw [bit,bit,List.getElem?_append_left a]

theorem second (a : xs.length≤i) (ys : List Bool) :
    bit (xs++ys) i=bit ys (i-xs.length) := by
  rw [bit,bit,List.getElem?_append_right a]

theorem low_unit (a : i<xs.length) (b : j<8) :
    bit (Quilt.left xs) (8*i+j)=bit (Quilt.head (bit xs i)) j := by
  induction xs generalizing i with
  | nil => simp at a
  | cons u xs ih =>
    rw [Quilt.left]
    have h : (Quilt.head u).length=8 := rfl
    cases i with
    | zero =>
      rw [first (by omega),Nat.mul_zero,Nat.zero_add]
      rfl
    | succ i =>
      rw [second (by omega),h,show 8*(i+1)+j-8=8*i+j by omega]
      exact ih (by simpa using a)

theorem high_unit (a : i<xs.length) (b : j<8) :
    bit (high xs) (8*i+j)=bit (crest (bit xs i)) j := by
  induction xs generalizing i with
  | nil => simp at a
  | cons u xs ih =>
    rw [high]
    have h : (crest u).length=8 := rfl
    cases i with
    | zero =>
      rw [first (by omega),Nat.mul_zero,Nat.zero_add]
      rfl
    | succ i =>
      rw [second (by omega),h,show 8*(i+1)+j-8=8*i+j by omega]
      exact ih (by simpa using a)

theorem mid_unit (a : i<xs.length) (b : j<8) :
    bit (middle xs) (8*(xs.length-1-i)+j)=bit (reply (bit xs i)) j := by
  induction xs generalizing i with
  | nil => simp at a
  | cons u xs ih =>
    rw [middle,List.length_cons]
    have h := (middle_size xs).1
    cases i with
    | zero =>
      rw [second (by omega),h,show 8*(xs.length+1-1-0)+j-8*xs.length=j by omega]
      rfl
    | succ i =>
      rw [first (by rw [List.length_cons] at a;omega),
        show xs.length+1-1-(i+1)=xs.length-1-i by omega]
      exact ih (by simpa using a)

#print axioms coordinate
#print axioms low_unit
#print axioms high_unit
#print axioms mid_unit
end LangtonsAnt.Pigment.Wicker
