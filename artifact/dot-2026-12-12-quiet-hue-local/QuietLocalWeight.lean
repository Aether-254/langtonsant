import QuietLocalRoster

/-!
# Discovery-weighted prices for the filtered roster

The table retains only part of the white-head Kraft mass.
This gives simultaneous prices from the span cap alone and
from the reduced slot cap together with the local bill.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueLocal
open HuePair (share multiplier peak charge)
open HueMarks (Word)
open Pigment.Prism (span)

variable {n d t k : Nat} {D : List Word} {w : Word}

theorem discard (D : List Word) (f : Word → Bool) (n : Nat) :
    ((D.filter f).map (share n)).sum≤(D.map (share n)).sum := by
  induction D with
  | nil => simp
  | cons w D ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · rw [List.map_cons,List.sum_cons]
      omega
    omega

theorem mass (n d t : Nat) :
    multiplier n*((table n d t).map (share n)).sum≤2^n :=
  Nat.le_trans (Nat.mul_le_mul_left _ (discard _ _ _)) (Nat.le_of_eq (HuePair.kraft n))

theorem ceiling (n d t k : Nat) :
    multiplier n*size n d t k≤peak k (table n d t) := by
  have hh := HuePair.gathering (n:=n) (D:=table n d t) included k
  apply Nat.le_of_mul_le_mul_left (c:=2^n) _ (Nat.pow_pos (by decide))
  rw [price,Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hh)
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (mass n d t)

theorem on_peak {P : Nat → Prop} (hz : P 0)
    (h : ∀ w∈D, P (2^span w*charge k w)) : P (peak k D) := by
  induction D with
  | nil => exact hz
  | cons w D ih =>
    rw [peak]
    by_cases ht : 2^span w*charge k w≤peak k D
    · rw [Nat.max_eq_right ht]
      exact ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [Nat.max_eq_left (by omega)]
    exact h w (List.mem_cons_self ..)

theorem any_mask (w : Word) (k : Nat) : charge k w≤2^span w := by
  have hp := HuePair.parts (HuePair.parity w)
  rw [HuePair.width] at hp
  rw [charge,HuePair.toll,←hp,Nat.pow_add]
  split
  · apply Nat.mul_le_mul_left
    simpa using HueMirror.volume_tilt (t:=1) (by decide)
      ((HuePair.parity w).count false) ((k-(HuePair.parity w).count true)/2)
  exact Nat.zero_le _

theorem span_price (n d t k : Nat) : multiplier n*size n d t k≤2^(2*d) := by
  apply Nat.le_trans (ceiling n d t k)
  apply on_peak (P:=fun x => x≤2^(2*d)) (Nat.zero_le _)
  intro w hw
  apply Nat.le_trans (Nat.mul_le_mul_left _ (any_mask w k))
  rw [←Nat.pow_add]
  have := (selected.mp hw).2.1
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem slot_price (n d t k : Nat) :
    7^t*(multiplier n*size n d t k)^2≤16^t*7^k := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ceiling n d t k) 2))
  apply on_peak (P:=fun x => 7^t*x^2≤16^t*7^k) (by simp)
  intro w hw
  have hp := HuePair.parts (HuePair.parity w)
  rw [HuePair.width] at hp
  rw [charge,←hp]
  exact HuePair.pad (selected.mp hw).2.2 (HuePair.square_price _ _ _)

end LangtonsAnt.BlackCountBound.Sluice.HueLocal
