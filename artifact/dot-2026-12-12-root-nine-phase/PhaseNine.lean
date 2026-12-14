import PhaseEight
import RootNine

/-!
# Sharper temporal escape for lists with nine, ten or eleven sites
-/

namespace LangtonsAnt.RangePower.Root.Phase

private theorem improved (s : State) (n : Nat) :
    ∀ p, 4*25*visits s n p ≤ 11*n+305 := fun p => nine_ceiling s p n

theorem improved_hue (xs : List Point) (s : State) (n : Nat) (C : Hue) :
    100*inside (part C xs) s n ≤
      min ((part C xs).length*(11*n+305)) (25*n+75) :=
  class_min (improved s n) C xs

theorem improved_list (xs : List Point) (s : State) (n : Nat) :
    (12-xs.length)*(3*n) ≤ 100*outside xs s n+2440 :=
  escape (δ:=3) (by decide) (by decide) (improved s n) xs

theorem improved_chord (xs : List Point) (s : State) (n : Nat) :
    (12-xs.length)*(3*n-535) ≤ 100*outside xs s n+300 := by
  have h := chord (show 25*n+3*25 ≤ 3*(11*n+305) by omega) (improved s n) xs
  rwa [show 25*n+3*25-2*(11*n+305)=3*n-535 by omega] at h

theorem improved_floor (xs : List Point) (s : State) (n : Nat) :
    (12-xs.length)*(100*(n/4)-2*(11*n+305)) ≤ 100*outside xs s n :=
  floor_pay (by omega) (improved s n) xs

variable {xs : List Point}

theorem improved_nine (h : xs.length ≤ 9) (s : State) (n : Nat) :
    9*n ≤ 100*outside xs s n+1905 := by
  have ht := Nat.le_trans (Nat.mul_le_mul_right _ (show 3 ≤ 12-xs.length by omega))
    (improved_chord xs s n)
  omega

theorem improved_ten (h : xs.length ≤ 10) (s : State) (n : Nat) :
    6*n ≤ 100*outside xs s n+1370 := by
  have ht := Nat.le_trans (Nat.mul_le_mul_right _ (show 2 ≤ 12-xs.length by omega))
    (improved_chord xs s n)
  omega

theorem improved_eleven (h : xs.length ≤ 11) (s : State) (n : Nat) :
    3*n ≤ 100*outside xs s n+685 := by
  have ht := Nat.le_trans (Nat.mul_le_mul_right _ (show 1 ≤ 12-xs.length by omega))
    (improved_floor xs s n)
  omega

theorem improved_windows (h : xs.length ≤ 11) (s : State) (T n : Nat) :
    3*n ≤ 100*outside xs (run s T) n+685 :=
  improved_eleven h (run s T) n

end LangtonsAnt.RangePower.Root.Phase
