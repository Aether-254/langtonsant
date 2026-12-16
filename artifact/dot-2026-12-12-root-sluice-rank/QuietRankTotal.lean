import QuietRankEnvelope

/-!
# Simultaneous charges by horizontal slices

The sum of the first k rank indicators is exactly the count
clipped at k. This avoids counting any snapshot/site incidence
twice, even if the maximizing cohorts for many ranks coincide.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankArea
open HueArea (count)
open Tubes (area)

def bill (s : State) (n : Nat) (xs : List Point) : Nat → Nat
  | 0 => 0
  | k+1 => bill s n xs k+height s n xs (k+1)

def price (s : State) (n : Nat) (xs : List Point) := bill s n xs xs.length

variable {s : State} {xs : List Point} {n j k : Nat}

theorem slices (h : Sheet s n xs) (k : Nat) :
    4*bill s n xs k≤area (fun i => min k (count s xs i)) 0 (2*n+3) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [bill,Nat.mul_add,clip,Tubes.add]
    exact Nat.add_le_add ih (rank_bound h (Nat.succ_pos k))

theorem bound (h : Sheet s n xs) : 4*price s n xs≤volume s n xs :=
  Nat.le_trans (slices h _) (Tubes.compare (fun _ => Nat.min_le_right _ _) _ _)

theorem all (s : State) (n : Nat) (xs : List Point) : size s n xs 1=xs.length := by
  unfold size cohort
  have he (p : Point) : 1≤radius s n p := Nat.le_max_left _ _
  simp [he]

theorem base (hd : xs.Nodup) (hj : 0<j) (hm : j≤xs.length) (s : State) (n : Nat) :
    1+2*(xs.length-j)≤height s n xs j := by
  have ht := threshold hd hj (s:=s) (n:=n) (D:=1) (by rwa [all])
  rwa [all] at ht

def premium (m r D : Nat) := D-(1+2*(m-r))

theorem improved (hd : xs.Nodup) (hj : 0<j) (hr : j≤size s n xs k) :
    1+2*(xs.length-j)+premium xs.length (size s n xs k) k≤height s n xs j := by
  have hs : size s n xs k≤xs.length := List.length_filter_le _ _
  have := base hd hj (Nat.le_trans hr hs) s n
  have := threshold hd hj hr
  unfold premium
  omega

theorem partial_bill (hd : xs.Nodup) (hj : j≤xs.length) (s : State) (n D : Nat) :
    2*j*xs.length+min j (size s n xs D)*premium xs.length (size s n xs D) D≤
      bill s n xs j+j*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hi := ih (by omega)
    rw [bill]
    by_cases hr : j+1≤size s n xs D
    · have he := improved hd (Nat.succ_pos j) hr
      simp only [Nat.succ_eq_add_one] at he
      rw [Nat.min_eq_left (by omega : j≤size s n xs D)] at hi
      rw [Nat.min_eq_left hr]
      simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
      omega
    have he := base hd (Nat.succ_pos j) hj s n
    simp only [Nat.succ_eq_add_one] at he
    rw [Nat.min_eq_right (by omega : size s n xs D≤j)] at hi
    rw [Nat.min_eq_right (by omega : size s n xs D≤j+1)]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega

theorem gain (hd : xs.Nodup) (s : State) (n D : Nat) :
    xs.length*xs.length+size s n xs D*premium xs.length (size s n xs D) D≤
      price s n xs := by
  have hs : size s n xs D≤xs.length := List.length_filter_le _ _
  have hh := partial_bill hd (Nat.le_refl _) s n D
  rw [Nat.min_eq_right hs,Nat.mul_assoc] at hh
  unfold price
  omega

theorem square (hd : xs.Nodup) (s : State) (n : Nat) :
    xs.length*xs.length≤price s n xs := by
  have := gain hd s n 1
  omega

end LangtonsAnt.BlackCountBound.Sluice.RankArea
