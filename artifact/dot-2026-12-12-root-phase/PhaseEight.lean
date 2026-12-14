import PhaseFloor
import PhaseChord
import RootEight

/-!
# Uniform escape in time from any eleven selected sites

The set may be chosen after observing the window. Constants are for
numbers of query times, not numbers of distinct exterior sites. The
list need not contain the starting site and may contain repetitions.
-/

namespace LangtonsAnt.RangePower.Root.Phase
noncomputable section

private theorem ordinary (s : State) (n : Nat) :
    ∀ p, 4*21*visits s n p ≤ 10*n+222 := by
  intro p
  have := eight_ceiling s p n
  omega

theorem per_hue (xs : List Point) (s : State) (n : Nat) (C : Hue) :
    84*inside (part C xs) s n ≤
      min ((part C xs).length*(10*n+222)) (21*n+63) :=
  class_min (ordinary s n) C xs

theorem any_list (xs : List Point) (s : State) (n : Nat) :
    (12-xs.length)*n ≤ 84*outside xs s n+1776 := by
  have h := escape (δ:=1) (by decide) (by decide) (ordinary s n) xs
  rwa [Nat.one_mul] at h

theorem rounded (xs : List Point) (s : State) (n : Nat) :
    (12-xs.length)*(84*(n/4)-2*(10*n+222)) ≤ 84*outside xs s n :=
  floor_pay (by omega) (ordinary s n) xs

theorem chord_cost (xs : List Point) (s : State) (n : Nat) :
    (12-xs.length)*(n-381) ≤ 84*outside xs s n+252 := by
  have h := chord (show 21*n+3*21 ≤ 3*(10*n+222) by omega) (ordinary s n) xs
  rwa [show 21*n+3*21-2*(10*n+222)=n-381 by omega] at h

variable {xs : List Point}

theorem nine (h : xs.length ≤ 9) (s : State) (n : Nat) :
    3*n ≤ 84*outside xs s n+1395 := by
  have ht := Nat.le_trans (Nat.mul_le_mul_right _ (show 3 ≤ 12-xs.length by omega))
    (chord_cost xs s n)
  omega

theorem ten (h : xs.length ≤ 10) (s : State) (n : Nat) :
    2*n ≤ 84*outside xs s n+1014 := by
  have ht := Nat.le_trans (Nat.mul_le_mul_right _ (show 2 ≤ 12-xs.length by omega))
    (chord_cost xs s n)
  omega

theorem eleven (h : xs.length ≤ 11) (s : State) (n : Nat) :
    n ≤ 84*outside xs s n+507 := by
  have ht := Nat.le_trans (Nat.mul_le_mul_right _ (show 1 ≤ 12-xs.length by omega))
    (rounded xs s n)
  omega

theorem eleven_windows (h : xs.length ≤ 11) (s : State) (T n : Nat) :
    n ≤ 84*outside xs (run s T) n+507 :=
  eleven h (run s T) n

end
end LangtonsAnt.RangePower.Root.Phase
