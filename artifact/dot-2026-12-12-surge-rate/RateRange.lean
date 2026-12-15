import RateBits

/-!
# A quadratic multiplier at triangular widths

There is no longer a log-log term in the multiplier. A sharper
triangular cutoff is included separately from its square corollary.
-/

namespace LangtonsAnt.RangePower.Surge.Rate
open Mouth.Pocket.Ten (rangeSize)

def budget (k : Nat) := tri k + ((k+6).log2 + 4)

theorem absorb {q k : Nat} (hk : budget k ≤ q) : 2*((k+6)*(span k+3)) ≤ 2^q := by
  have hb := (Nat.log2_lt (by omega : k+6≠0)).mp (Nat.lt_succ_self _)
  have hc : 8*(k+6) ≤ 2^((k+6).log2+4) := by
    rw [Nat.pow_succ] at hb
    rw [Nat.pow_add]
    change 8*(k+6) ≤ _*16
    omega
  calc
    _ ≤ 2*((k+6)*(4*span k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (by have := span_pos k;omega))
    _ = span k * (8*(k+6)) := by rw [show (8:Nat)=2*4 by decide];ac_rfl
    _ ≤ span k * 2^((k+6).log2+4) := Nat.mul_le_mul_left _ hc
    _ = 2^budget k := by rw [span,budget,←Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hk

theorem unscaled (s : State) (n k : Nat) :
    2*(n.log2*2^k) ≤ ((k+6)*weight k+6)*rangeSize s n + 2*((k+6)*(span k+3)*2^k) := by
  let T := rangeSize s n
  let D := 2^k
  let R := (T-1)/2
  let P := weight k * R / D
  have h := bits (duration s n k)
  change n.log2 ≤ (k+6)*(P+1+span k)+3*(T/D)+(2*k+5) at h
  rw [show P+1+span k=P+(1+span k) by omega,Nat.mul_add] at h
  have ha : n.log2 ≤ (k+6)*P + 3*(T/D) + (k+6)*(span k+3) := by
    rw [Nat.mul_add _ 1,Nat.mul_one] at h
    rw [Nat.mul_add _ (span k),Nat.mul_comm (k+6) 3]
    omega
  have hh := Nat.mul_le_mul_right D ha
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc _ P,Nat.mul_assoc 3] at hh
  have hp : 2*((k+6)*(P*D)) ≤ (k+6)*weight k*T := by
    rw [Nat.mul_left_comm 2,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have hf : P*D ≤ weight k*R := Nat.div_mul_le_self _ _
    apply Nat.le_trans (Nat.mul_le_mul_left 2 hf)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by unfold R;omega)
  have ht := Nat.div_mul_le_self T D
  rw [Nat.add_mul _ 6]
  change 2*(n.log2*D) ≤ (k+6)*weight k*T+6*T+2*((k+6)*(span k+3)*D)
  omega

theorem quadratic (k : Nat) : (k+6)*weight k+6 ≤ 2*(k+6)^2 := by
  have hh := Nat.mul_le_mul_left (k+6) (weight_le k)
  rw [Nat.mul_add,Nat.mul_left_comm (k+6) 2,Nat.mul_comm (k+6) 11] at hh
  rw [Nat.pow_two,Nat.mul_add (k+6) k,Nat.mul_comm (k+6) 6]
  omega

theorem scaled (s : State) (n k : Nat) (hk : budget k ≤ n.log2.log2) :
    n.log2*2^k ≤ 2*(k+6)^2*rangeSize s n := by
  by_cases hz : n.log2=0
  · simp [hz]
  have ha := Nat.le_trans (absorb hk) ((Nat.le_log2 hz).mp (Nat.le_refl _))
  have hh := Nat.mul_le_mul_right (2^k) ha
  rw [Nat.mul_assoc 2] at hh
  have hu := unscaled s n k
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (quadratic k))
  omega

private theorem log_short (k : Nat) (hk : 6≤k) : (k+6).log2 ≤ k := by
  have ht : k+6<2^(k+1) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k=5
      · rw [h];decide
      have := ih (by omega)
      rw [Nat.pow_succ _ (k+1)];omega
  exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega : k+6≠0)).mpr ht)

theorem budget_square {k q : Nat} (hk : 6≤k) (h : (k+2)^2≤2*q) : budget k ≤ q := by
  have := log_short k hk
  unfold budget tri
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_comm k 2] at h
  rw [Nat.mul_succ];omega

theorem scaled_window (s : State) (n t k : Nat) (A : List Point)
    (ha : ∀ i, i<n → (LangtonsAnt.run s (t+i)).pos∈A) (hk : budget k ≤ n.log2.log2) :
    n.log2*2^k ≤ 2*(k+6)^2*A.length :=
  Nat.le_trans (scaled (LangtonsAnt.run s t) n k hk) (Nat.mul_le_mul_left _ (cover ha))

end LangtonsAnt.RangePower.Surge.Rate
