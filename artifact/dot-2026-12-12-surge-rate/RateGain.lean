import RateRange

/-!
# Denominator-free range gain with logarithmic loss coefficient two

At gain index k choose r = k + 2*floor(log₂(k+1)) + 9.
The extra factor 2^(r-k) absorbs the entire quadratic multiplier.
-/

namespace LangtonsAnt.RangePower.Surge.Rate
open Mouth.Pocket.Ten (rangeSize)

def shift (k : Nat) := k+2*(k+1).log2+9

def cutoff (k : Nat) := (k+2*(k+1).log2+11)^2

theorem same_cutoff (s : State) (n k : Nat) (hk : (k+5)*(k+5)≤2*n.log2.log2) :
    n.log2*2^k ≤ 2*(k+6)^2*rangeSize s n := by
  apply scaled
  have := Nat.log2_le_self (k+6)
  unfold budget tri
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_comm k 5] at hk
  rw [Nat.mul_succ];omega

theorem gap (k : Nat) : 2*(shift k+6)^2*2^k ≤ 2^shift k := by
  let d := (k+1).log2
  have hd : k+1 < 2^(d+1) := (Nat.log2_lt (by omega : k+1≠0)).mp (Nat.lt_succ_self _)
  have hu : d+1 ≤ 2^d := by
    induction d with
    | zero => decide
    | succ d ih => rw [Nat.pow_succ];omega
  rw [Nat.pow_succ] at hd
  have hm : shift k+6 ≤ 15*2^d := by
    change k+2*d+9+6 ≤ 15*2^d
    omega
  calc
    _ ≤ 2*(15*2^d)^2*2^k := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _))
    _ = 2*15^2*((2^d)^2)*2^k := by rw [Nat.mul_pow,←Nat.mul_assoc 2]
    _ ≤ 2^9*((2^d)^2)*2^k := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide))
    _ = 2^shift k := by
      rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
      congr 1
      change 9+d*2+k=k+2*d+9
      omega

theorem gain_tri (s : State) (n k : Nat) (hk : budget (shift k) ≤ n.log2.log2) :
    n.log2*2^k ≤ rangeSize s n := by
  have hs := scaled s n (shift k) hk
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=shift k) (by decide : 0<2))
  calc
    _ = (n.log2*2^shift k)*2^k := by rw [Nat.mul_left_comm,←Nat.mul_assoc]
    _ ≤ (2*(shift k+6)^2*rangeSize s n)*2^k := Nat.mul_le_mul_right _ hs
    _ = (2*(shift k+6)^2*2^k)*rangeSize s n := by rw [Nat.mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ (gap k)

theorem gain (s : State) (n k : Nat) (hk : cutoff k ≤ 2*n.log2.log2) :
    n.log2*2^k ≤ rangeSize s n :=
  gain_tri s n k (budget_square (by unfold shift;omega) hk)

theorem gain_window (s : State) (n t k : Nat) (A : List Point)
    (ha : ∀ i, i<n → (LangtonsAnt.run s (t+i)).pos∈A) (hk : cutoff k ≤ 2*n.log2.log2) :
    n.log2*2^k ≤ A.length :=
  Nat.le_trans (gain (LangtonsAnt.run s t) n k hk) (cover ha)

end LangtonsAnt.RangePower.Surge.Rate
