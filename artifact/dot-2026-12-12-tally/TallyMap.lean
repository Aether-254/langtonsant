import TallyRate

/-!
# Pricing the translated rays with one spare mark

There are 104 poses and 22 rays. The phase-specific two-parity
price is checked only at minimum radius and the first cap with
slack. Larger radii and caps are handled by monotonicity, not
further search.
-/
namespace LangtonsAnt.Pigment.Tally
open Dial Seal Fuse SpanRay Pocket
set_option maxHeartbeats 0
variable {R C k : Nat} {i j : Fin 104}

def count (i : Fin 104) : Nat :=
  let sizes : List Nat :=
    [14,14,13,14,15,15,15,14,15,14,13,12,11,12,13,14,15,14,15,16,15,16,17,18,19,18,
     17,16,15,16,15,16,17,18,19,18,19,20,21,22,21,20,19,18,19,18,19,19,20,21,20,21,
     20,19,20,21,20,19,18,17,18,19,18,17,18,18,18,18,17,16,17,18,17,17,16,15,15,14,
     13,13,12,13,12,11,12,13,14,15,14,13,14,13,12,13,14,14,15,14,13,14,14,15,16,15]
  sizes[i.val]?.getD 0

def CountOK : Prop := ∀ i : Fin 104, count i=(mask i).length

def Bill (i j : Fin 104) : Prop :=
  let d := min ((point i).1-(point j).1) ((point j).2-(point i).2)
  104*(d/2)+j.val < (i.val:Int)+even (capacity i) (count i+1) ∧
  104*((d+1)/2)+j.val < (i.val:Int)+52+odd (capacity i) (count i+1)

def PriceOK : Prop := ∀ (i : Fin 104) (w : Fin 11) (e : Fin 2), Bill i (ray w e)

def SmallOK : Prop := ∀ i : Fin 104, capacity i≤3 → count i≤13 →
    (i.val=12 ∧ count i=11) ∨ 84≤i.val

theorem ray_deadline (a : 3≤R) (b : 12≤C) (e : capacity i≤R) (u : count i<C)
    (bill : Bill i j) (hit : Near (point i) R (shift k (point j))) :
    104*k+j.val<i.val+toll R C := by
  obtain ⟨_,r,l,_⟩ := hit
  simp only [shift] at r l
  let d := min ((point i).1-(point j).1) ((point j).2-(point i).2)
  have lim : 2*(k:Int)≤R+d := by unfold d;omega
  have s := even_mono (c:=count i+1) e u
  have t := odd_mono (c:=count i+1) e u
  change 104*(d/2)+j.val < (i.val:Int)+even (capacity i) (count i+1) ∧
    104*((d+1)/2)+j.val < (i.val:Int)+52+odd (capacity i) (count i+1) at bill
  rw [wide a b]
  split <;> omega

#print axioms ray_deadline
end LangtonsAnt.Pigment.Tally
