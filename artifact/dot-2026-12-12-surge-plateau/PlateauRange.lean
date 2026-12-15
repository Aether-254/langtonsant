import PlateauBits
import RatioBudget

/-!
# A linear multiplier at the earlier triangular cutoff

The excess term from the initial saturated run is at most
one seventh of the available bits once k reaches three.
-/

namespace LangtonsAnt.RangePower.Surge.Plateau
open Mouth.Pocket.Ten (rangeSize)
open Rate (budget)

theorem unscaled (s : State) (n k : Nat) :
    2*(n.log2*2^k) ≤ ((k+6)*16+6)*rangeSize s n + 2*((k+6)*(span k+3)*2^k) := by
  let T := rangeSize s n
  let D := 2^k
  let R := (T-1)/2
  let P := 16 * R / D
  have h := bits s n k
  change n.log2 ≤ (k+6)*(P+1+span k)+3*(T/D)+(2*k+5) at h
  rw [show P+1+span k=P+(1+span k) by omega,Nat.mul_add] at h
  have ha : n.log2 ≤ (k+6)*P + 3*(T/D) + (k+6)*(span k+3) := by
    rw [Nat.mul_add _ 1,Nat.mul_one] at h
    rw [Nat.mul_add _ (span k),Nat.mul_comm (k+6) 3]
    omega
  have hh := Nat.mul_le_mul_right D ha
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc _ P,Nat.mul_assoc 3] at hh
  have hp : 2*((k+6)*(P*D)) ≤ (k+6)*16*T := by
    rw [Nat.mul_left_comm 2,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have hf : P*D ≤ 16*R := Nat.div_mul_le_self _ _
    apply Nat.le_trans (Nat.mul_le_mul_left 2 hf)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by unfold R;omega)
  have ht := Nat.div_mul_le_self T D
  rw [Nat.add_mul _ 6]
  change 2*(n.log2*D) ≤ (k+6)*16*T+6*T+2*((k+6)*(span k+3)*D)
  omega


theorem absorb {q k : Nat} (hn : 3≤k) (hk : budget k ≤ q) :
    7*((k+6)*(span k+3)) ≤ 2^q := by
  have hh : 21 ≤ span k := Nat.le_trans (by decide : 21≤span 3) (span_mono hn)
  have hb := (Nat.log2_lt (by omega : k+6≠0)).mp (Nat.lt_succ_self _)
  have hc : 8*(k+6) ≤ 2^((k+6).log2+4) := by
    rw [Nat.pow_succ] at hb
    rw [Nat.pow_add]
    change 8*(k+6) ≤ _*16
    omega
  calc
    _ = (k+6)*(7*(span k+3)) := Nat.mul_left_comm _ _ _
    _ ≤ (k+6)*(8*span k) := Nat.mul_le_mul_left _ (by omega)
    _ = span k * (8*(k+6)) := by ac_rfl
    _ ≤ span k * 2^((k+6).log2+4) := Nat.mul_le_mul_left _ hc
    _ = 2^budget k := by rw [span,budget,←Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hk

theorem scaled (s : State) (n k : Nat) (hk : budget k ≤ n.log2.log2) :
    n.log2*2^k ≤ 10*(k+6)*rangeSize s n := by
  by_cases hz : n.log2=0
  · simp [hz]
  by_cases hn : 3≤k
  · have ha := Nat.le_trans (absorb hn hk) ((Nat.le_log2 hz).mp (Nat.le_refl _))
    have hh := Nat.mul_le_mul_right (2^k) ha
    rw [Nat.mul_assoc 7] at hh
    have hu := unscaled s n k
    rw [Nat.add_mul,Nat.mul_comm (k+6) 16,Nat.mul_assoc 16] at hu
    rw [Nat.mul_assoc 10]
    have ht := Nat.mul_le_mul_right (rangeSize s n) (show 6≤k+6 by omega)
    omega
  · have he : 2^k ≤ 4 := Nat.pow_le_pow_right (by decide) (show k≤2 by omega)
    have hm := Nat.mul_le_mul (coarse s n) he
    rw [Nat.mul_right_comm 4] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega))

theorem scaled_window (s : State) (n t k : Nat) (A : List Point)
    (ha : ∀ i, i<n → (LangtonsAnt.run s (t+i)).pos∈A) (hk : budget k ≤ n.log2.log2) :
    n.log2*2^k ≤ 10*(k+6)*A.length :=
  Nat.le_trans (scaled (LangtonsAnt.run s t) n k hk) (Nat.mul_le_mul_left _ (cover ha))

end LangtonsAnt.RangePower.Surge.Plateau
