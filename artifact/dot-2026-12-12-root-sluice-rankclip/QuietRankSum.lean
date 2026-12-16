import QuietRankProfile

/-!
# Finite sums over the real ranks only
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankClip
open RangePower.Root.Phase (Hue part total)
open RankArea (height bill cost)
open Tubes (area)
noncomputable section

variable {s : State} {xs : List Point} {n k : Nat} {f g : Hue → Nat → Nat}

theorem sum_le {u v : Nat → Nat} (h : ∀ j, 0<j → j≤k → u j≤v j) :
    over u k≤over v k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.add_le_add (ih (fun j hj hk => h j hj (by omega)))
      (h _ (Nat.succ_pos k) (Nat.le_refl _))

theorem series_le (h : ∀ C j, 0<j → j≤(part C xs).length →
    f C (height s n (part C xs) j)≤g C (height s n (part C xs) j)) :
    series s n xs f≤series s n xs g := by
  have ht (C : Hue) :
      over (fun j => f C (height s n (part C xs) j)) (part C xs).length≤
        over (fun j => g C (height s n (part C xs) j)) (part C xs).length :=
    sum_le (h C)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ht _) (ht _)) (ht _)) (ht _)

theorem congr (h : ∀ C j, 0<j → j≤(part C xs).length →
    f C (height s n (part C xs) j)=g C (height s n (part C xs) j)) :
    series s n xs f=series s n xs g :=
  Nat.le_antisymm (series_le (fun C j hj hm => Nat.le_of_eq (h C j hj hm)))
    (series_le (fun C j hj hm => Nat.le_of_eq (h C j hj hm).symm))

theorem sum_add (u v : Nat → Nat) (k : Nat) :
    over (fun j => u j+v j) k=over u k+over v k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [over,ih,over,over];omega

theorem plus (s : State) (n : Nat) (xs : List Point) (f g : Hue → Nat → Nat) :
    series s n xs (fun C h => f C h+g C h)=series s n xs f+series s n xs g := by
  simp only [series,total,sum_add]
  omega

theorem sum_mul (u : Nat → Nat) (c k : Nat) :
    over (fun j => c*u j) k=c*over u k := by
  induction k with
  | zero => simp [over]
  | succ k ih => rw [over,ih,over,Nat.mul_add]

theorem scale (s : State) (n : Nat) (xs : List Point) (c : Nat) (f : Hue → Nat → Nat) :
    series s n xs (fun C h => c*f C h)=c*series s n xs f := by
  simp only [series,total,sum_mul,Nat.mul_add]

theorem repeats (k c : Nat) : over (fun _ => c) k=k*c := by
  induction k with
  | zero => simp [over]
  | succ k ih => rw [over,ih,Nat.succ_mul]

theorem repetitions (s : State) (n : Nat) (xs : List Point) (f : Hue → Nat) :
    series s n xs (fun C _ => f C)=total (fun C => (part C xs).length*f C) := by
  simp only [series,repeats]

theorem plain (s : State) (n : Nat) (xs : List Point) :
    series s n xs (fun _ h => h)=cost s n xs := by
  have eh (ys : List Point) (k : Nat) : over (height s n ys) k=bill s n ys k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [over,ih,bill]
  simp only [series,cost,RankArea.price,eh]

theorem time_sum (f : Nat → Nat → Nat) (k a z : Nat) :
    area (fun i => over (fun j => f j i) k) a z=over (fun j => area (f j) a z) k := by
  induction k with
  | zero =>
    simp only [area,over]
    induction List.range (z-a) with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  | succ k ih => simp only [over,Tubes.add,ih]

theorem integrate (s : State) (n : Nat) (xs : List Point) (f : Hue → Nat → Nat → Nat)
    (a z : Nat) :
    area (fun i => series s n xs (fun C h => f C h i)) a z=
      series s n xs (fun C h => area (f C h) a z) := by
  simp only [series,total,Tubes.add,time_sum]

end
end LangtonsAnt.BlackCountBound.Sluice.RankClip
