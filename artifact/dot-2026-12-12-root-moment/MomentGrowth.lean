import MomentLayer

/-!
# Exponential return moments are at least logarithmic on average

Only completed gaps are counted. Selecting fewer visits is
allowed, with the corresponding gaps between the selected times.
-/

namespace LangtonsAnt.RangePower.Root.Shift.Return
open DiagonalStrip (visitTimes)

variable {s : State} {p : Point} {xs : List Nat} {k : Nat}

theorem Hits.charged (h : Hits s p xs) (hk : 1≤k) :
    (32*k+38)*xs.length + 9*loss xs.length k ≤ 8*(mark k (gaps xs)+9^k) := by
  have hd : Clock (gaps xs) := h.clock
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k=0
    · subst k
      have hl := loss_step xs.length 0
      rw [show loss xs.length 0=2*xs.length by simp [loss]] at hl
      rw [hd.base]
      cases xs with
      | nil => simp [loss]
      | cons i ys =>
        rw [gap_count]
        simp only [List.length_cons] at hl ⊢
        omega
    have hi := ih (by omega)
    have hl := loss_step xs.length k
    have ht := price_tail (h.tail_bound k)
    rw [hd.increment,Nat.pow_succ]
    rw [Nat.add_mul,Nat.mul_assoc 32] at hi
    rw [Nat.add_mul,Nat.mul_succ,Nat.add_mul,Nat.mul_assoc 32]
    omega

theorem Hits.moment_bound (h : Hits s p xs) (hk : 1≤k) (hv : 9^k≤xs.length) :
    (16*k+15)*xs.length ≤ 4*moment (gaps xs) := by
  have ht := h.charged hk
  have hu := Clock.total h.clock k
  rw [Nat.add_mul,Nat.mul_assoc 32] at ht
  rw [Nat.add_mul,Nat.mul_assoc 16]
  omega

theorem Hits.diverges (h : Hits s p xs) (hk : 1≤k) (hv : 9^k≤xs.length) :
    (4*k+3)*xs.length < moment (gaps xs) := by
  have ht := h.moment_bound hk hv
  have hp := Nat.pow_pos (n:=k) (by decide : 0<9)
  rw [Nat.add_mul,Nat.mul_assoc 16] at ht
  rw [Nat.add_mul,Nat.mul_assoc 4]
  omega

theorem tail_count (s : State) (p : Point) (n w : Nat) :
    visits s n p ≤ (2*9^w+1)*(tails w (gaps (visitTimes s p n))+1) :=
  (full s p n).tail_bound w

theorem lower (s : State) (p : Point) (n : Nat) (hk : 1≤k) (hv : 9^k≤visits s n p) :
    (16*k+15)*visits s n p ≤ 4*moment (gaps (visitTimes s p n)) :=
  (full s p n).moment_bound hk hv

theorem unbounded (s : State) (p : Point) (n A : Nat) (hv : 9^(A+1)≤visits s n p) :
    A*visits s n p < moment (gaps (visitTimes s p n)) := by
  have ht := (full s p n).diverges (k:=A+1) (by omega) hv
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : A≤4*(A+1)+3)) ht

end LangtonsAnt.RangePower.Root.Shift.Return
