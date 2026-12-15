import BookChart

/-!
# The affine lines supported by the short-window table

For a patch budget m, a block of length width m requires gain m
exterior queries. A remainder either costs no query, or is paid
for by the first exterior corner and the same slope. That corner
is needed only at m equal to 3, 5, 7 or 9.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook

def shelf (m : Nat) :=
  if m≤1 then 3 else if m≤3 then 5 else if m≤4 then 9 else if m≤12 then 17 else 18

def width (m : Nat) := cap (shelf m)+1
def gain (m : Nat) := shelf m+1-m
def hinge (m : Nat) := if m=3 ∨ m=5 ∨ m=7 ∨ m=9 then 1 else 0

def Price (m q a K : Nat) :=
  q*cap m≤K ∧ q*cap (m+hinge m)≤a*hinge m+K

def offset (m q a : Nat) :=
  max (q*cap m) (q*cap (m+hinge m)-a*hinge m)

variable {m q a K e : Nat}

theorem price_iff : Price m q a K ↔ offset m q a≤K := by
  rw [Price,offset,Nat.max_le]
  omega

theorem shelf_bounds (hm : m≤18) : m≤shelf m ∧ shelf m≤18 := by
  unfold shelf
  repeat' first | split | omega

theorem hinge_small (m : Nat) : hinge m≤1 := by
  unfold hinge
  split <;> decide

set_option maxHeartbeats 1800000 in
theorem staircase (hm : m≤18) (hp : 0<e) (he : m+e≤shelf m) :
    gain m*cap (m+e) ≤ gain m*cap (m+hinge m)+width m*(e-hinge m) := by
  have ht : ∀ i d : Fin 19, 0<d.val → i.val+d.val≤shelf i.val →
      gain i.val*cap (i.val+d.val) ≤
        gain i.val*cap (i.val+hinge i.val)+width i.val*(d.val-hinge i.val) := by decide
  have := (shelf_bounds hm).2
  exact ht ⟨m,by omega⟩ ⟨e,by omega⟩ hp he

theorem scale {r x y L d : Nat} (hr : 0<r) (hl : q*L≤a*r) (hx : r*x≤r*y+L*d) :
    q*x≤q*y+a*d := by
  apply Nat.le_of_mul_le_mul_left _ hr
  rw [Nat.mul_add,show r*(q*x)=q*(r*x) by ac_rfl,
    show r*(q*y)=q*(r*y) by ac_rfl,show r*(a*d)=(a*r)*d by ac_rfl]
  have := Nat.mul_le_mul_left q hx
  rw [Nat.mul_add,←Nat.mul_assoc q L] at this
  exact Nat.le_trans this (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)

theorem short_fee (hm : m≤18) (hr : q*width m≤a*gain m) (hk : Price m q a K)
    (he : m+e≤shelf m) : q*cap (m+e)≤a*e+K := by
  by_cases hp : 0<e
  · have hu := (shelf_bounds hm).1
    have hx := scale (by unfold gain; omega) hr (staircase hm hp he)
    have hf := hinge_small m
    have heq : a*e=a*hinge m+a*(e-hinge m) := by
      rw [←Nat.mul_add,Nat.add_sub_of_le (by omega : hinge m≤e)]
    have := hk.2
    omega
  · rw [show e=0 by omega,Nat.add_zero,Nat.mul_zero,Nat.zero_add]
    exact hk.1

end LangtonsAnt.RangePower.Root.TraceBook
