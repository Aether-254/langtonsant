import EdgePrice

/-! Eliminate the slope difference. The result has a single fixed
denominator, even for nonprimitive normals approaching the diagonal. -/
namespace LangtonsAnt.Oblique
open Tilt

namespace Flow
variable {a b W : Nat}

variable {rate : Nat → Nat}

/-- Keep the two orientations distinct: in the rising orientation b
is the larger coefficient, saving eighteen times the slope difference. -/
theorem PriceFor.combine (h : PriceFor rate a b W) (hp : 0 < limitFor rate) (hn : a ≠ b)
    (gap : 16*min a b + delta a b ≤ W) :
    2*min a b ≤ (if a < b then limitFor rate else limitFor rate+18)*(W-16*min a b) := by
  have hg := Nat.gcd_le_right (2*b) (show 0 < delta a b by unfold delta;omega)
  have le : delta a b ≤ W-16*min a b := by omega
  unfold PriceFor reachFor at h
  rw [Nat.add_mul] at h
  by_cases hab : a < b
  · rw [ite_eq_left hab]
    have hl := Nat.mul_le_mul_left (limitFor rate-1) le
    rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul] at hl
    have hx := Nat.mul_le_mul_right (delta a b) hp
    have hy := Nat.mul_le_mul_right (W-16*min a b) hp
    rw [Nat.one_mul] at hx hy
    have := show b = min a b + delta a b by unfold delta;omega
    omega
  · rw [ite_eq_right hab,Nat.add_mul]
    have := Nat.mul_le_mul_left (limitFor rate) le
    omega

theorem PriceFor.uniform (h : PriceFor rate a b W) (hp : 0 < limitFor rate) (hn : a ≠ b)
    (gap : 16*min a b + delta a b ≤ W) :
    2*min a b ≤ (limitFor rate+18)*(W-16*min a b) := by
  apply Nat.le_trans (h.combine hp hn gap)
  exact Nat.mul_le_mul_right _ (by split <;> omega)

theorem PriceFor.dyadic {p : Nat} (h : PriceFor rate a b W)
    (hp : 0 < limitFor rate) (hs : limitFor rate + 18 < 2^(p+1)) (hn : a ≠ b)
    (gap : 16*min a b + delta a b ≤ W) :
    min a b < 2^p*(W-16*min a b) := by
  have hpos : 0 < W-16*min a b := by unfold delta at gap;omega
  have hlt := Nat.lt_of_le_of_lt (h.uniform hp hn gap) (Nat.mul_lt_mul_of_pos_right hs hpos)
  rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

theorem limit_pos : 0 < limit := Nat.lt_trans (Nat.pow_pos (by decide)) limit_size.1

theorem Price.combine (h : Price a b W) (hn : a ≠ b)
    (gap : 16*min a b + delta a b ≤ W) :
    2*min a b ≤ (if a < b then limit else limit+18)*(W-16*min a b) :=
  PriceFor.combine h limit_pos hn gap

theorem Price.uniform (h : Price a b W) (hn : a ≠ b)
    (gap : 16*min a b + delta a b ≤ W) :
    2*min a b ≤ (limit+18)*(W-16*min a b) :=
  PriceFor.uniform h limit_pos hn gap

set_option exponentiation.threshold 265 in
/-- One simple strict separation, valid in either orientation. -/
theorem Price.dyadic (h : Price a b W) (hn : a ≠ b)
    (gap : 16*min a b + delta a b ≤ W) :
    min a b < 2^264*(W-16*min a b) :=
  PriceFor.dyadic (p:=264) h limit_pos limit_size.2 hn gap

theorem Price.rising (h : Price a b W) (hab : a < b)
    (gap : 15*a+b ≤ W) : a < 2^264*(W-16*a) := by
  have hw := h.dyadic (by omega) (by unfold delta;omega)
  rwa [Nat.min_eq_left (Nat.le_of_lt hab)] at hw

end Flow

#print axioms Flow.Price.combine
#print axioms Flow.Price.uniform
#print axioms Flow.Price.dyadic
#print axioms Flow.Price.rising
end LangtonsAnt.Oblique
