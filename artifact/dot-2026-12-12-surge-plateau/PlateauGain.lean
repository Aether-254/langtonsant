import PlateauRange

/-!
# A single logarithmic loss in the gain index

At gain index k, the width parameter r=k+floor(log₂(k+8))+5
absorbs the whole linear multiplier.
-/

namespace LangtonsAnt.RangePower.Surge.Plateau
open Mouth.Pocket.Ten (rangeSize)
open Rate (budget budget_square)

def shift (k : Nat) := k+(k+8).log2+5

def cutoff (k : Nat) := (k+(k+8).log2+7)^2

theorem same_cutoff (s : State) (n k : Nat) (hk : (k+5)*(k+5)≤2*n.log2.log2) :
    n.log2*2^k ≤ 10*(k+6)*rangeSize s n := by
  apply scaled
  have := Nat.log2_le_self (k+6)
  unfold Rate.budget tri
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_comm k 5] at hk
  rw [Nat.mul_succ];omega

theorem pay (k : Nat) : 10*(shift k+6)*2^k ≤ 2^shift k := by
  let d := (k+8).log2
  have hd : k+8<2^(d+1) := (Nat.log2_lt (by omega : k+8≠0)).mp (Nat.lt_succ_self _)
  have hl : 3≤d := (Nat.le_log2 (by omega : k+8≠0)).mpr (by omega)
  have aux (d : Nat) (hh : 3≤d) : d+2 ≤ 2^d := by
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases hn : d=2
      · rw [hn];decide
      have := ih (by omega)
      rw [Nat.pow_succ];omega
  have hu := aux d hl
  rw [Nat.pow_succ] at hd
  have hh : 10*(shift k+6) ≤ 2^(d+5) := by
    rw [Nat.pow_add]
    change 10*(k+d+5+6) ≤ _*32
    omega
  have ht := Nat.mul_le_mul_right (2^k) hh
  rwa [←Nat.pow_add,show d+5+k=shift k by change d+5+k=k+d+5;omega] at ht

theorem gain_tri (s : State) (n k : Nat) (hk : budget (shift k) ≤ n.log2.log2) :
    n.log2*2^k ≤ rangeSize s n := by
  have hs := scaled s n (shift k) hk
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=shift k) (by decide : 0<2))
  calc
    _ = (n.log2*2^shift k)*2^k := by rw [Nat.mul_left_comm,←Nat.mul_assoc]
    _ ≤ (10*(shift k+6)*rangeSize s n)*2^k := Nat.mul_le_mul_right _ hs
    _ = (10*(shift k+6)*2^k)*rangeSize s n := by rw [Nat.mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ (pay k)

theorem gain (s : State) (n k : Nat) (hk : cutoff k ≤ 2*n.log2.log2) :
    n.log2*2^k ≤ rangeSize s n := by
  have hu : 3≤(k+8).log2 := (Nat.le_log2 (by omega : k+8≠0)).mpr (by omega)
  apply gain_tri
  apply budget_square (by unfold shift;omega)
  rwa [show shift k+2=k+(k+8).log2+7 by unfold shift;omega]

theorem gain_window (s : State) (n t k : Nat) (A : List Point)
    (ha : ∀ i, i<n → (LangtonsAnt.run s (t+i)).pos∈A) (hk : cutoff k ≤ 2*n.log2.log2) :
    n.log2*2^k ≤ A.length :=
  Nat.le_trans (gain (LangtonsAnt.run s t) n k hk) (cover ha)

end LangtonsAnt.RangePower.Surge.Plateau
