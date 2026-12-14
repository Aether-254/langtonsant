import ProfileScale

/-!
# A bound without a denominator

Floor logarithms suffice throughout; no real-number library is needed.
-/

namespace LangtonsAnt.RangePower.Profile
open Mouth.Pocket.Ten (rangeSize)

def cutoff (k : Nat) := (k+2*(k+1).log2+14)^2

private theorem minimum (k : Nat) : k < cutoff k := by
  unfold cutoff
  rw [Nat.pow_two]
  have := Nat.le_mul_of_pos_right (k+2*(k+1).log2+14)
    (by omega : 0<k+2*(k+1).log2+14)
  omega

private theorem affordable (k q : Nat) (hq : q < cutoff (k+1)) :
    4*(q+(k+2*(k+1).log2+11)+6)*2^k ≤ 2^(k+2*(k+1).log2+11) := by
  let t := (k+1).log2
  let r := k+2*t+11
  have ht : k+1 < 2^(t+1) := (Nat.log2_lt (by omega : k+1≠0)).mp (Nat.lt_succ_self _)
  rw [Nat.pow_succ] at ht
  have hb : q+r+6 ≤ (3*k+20)^2 := by
    have h₁ := Nat.log2_le_self (k+1+1)
    have h₂ := Nat.log2_le_self (k+1)
    unfold cutoff at hq
    have h₃ := Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_left
      (show k+1+2*(k+1+1).log2+14 ≤ 3*k+19 by omega) _)
    rw [Nat.pow_two] at h₃
    rw [Nat.pow_two,Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_add,Nat.add_mul] at h₃
    unfold r t
    omega
  have he : 3*k+20 ≤ 20*2^t := by omega
  have hu := Nat.le_trans hb (Nat.pow_le_pow_left he _)
  have hv : 4*(q+r+6) ≤ 2^(2*t+11) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ hu)
    rw [Nat.mul_pow,← Nat.pow_mul,Nat.pow_add,Nat.mul_comm t 2,Nat.mul_comm _ (2^11),
      ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  rw [Nat.mul_comm _ (2^k),Nat.add_assoc k, Nat.pow_add 2 k]
  exact Nat.mul_le_mul_left _ hv

/-- Beyond the displayed cutoff, every interval needs at least 2^k
times its floored binary log duration in distinct queried sites. -/
theorem gain (s : State) (n k : Nat) (hk : cutoff k ≤ n.log2.log2) :
    n.log2 * 2^k ≤ rangeSize s n := by
  let q := n.log2.log2
  suffices aux : ∀ d k : Nat, q ≤ k+d → cutoff k ≤ q → n.log2 * 2^k ≤ rangeSize s n from
    aux q k (by omega) hk
  intro d
  induction d with
  | zero =>
    intro k he hh
    have := minimum k
    omega
  | succ d ih =>
    intro k he hh
    by_cases hu : cutoff (k+1) ≤ q
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.le_succ k))) (ih (k+1) (by omega) hu)
    let r := k+2*(k+1).log2+11
    have hr : (r+3)*(r+3) ≤ q := by
      unfold cutoff at hh
      rw [Nat.pow_two] at hh
      exact hh
    have ha : 4*(q+r+6)*2^k ≤ 2^r := affordable k q (by omega)
    have hp := scaled s n r hr
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=r) (by decide : 0<2))
    calc
      _ = (n.log2*2^r)*2^k := by ac_rfl
      _ ≤ (4*(q+r+6)*rangeSize s n)*2^k := Nat.mul_le_mul_right _ hp
      _ = (4*(q+r+6)*2^k)*rangeSize s n := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ha

theorem gain_window (s : State) (n t k : Nat) (A : List Point)
    (ha : ∀ i, i<n → (run s (t+i)).pos ∈ A) (hk : cutoff k ≤ n.log2.log2) :
    n.log2 * 2^k ≤ A.length :=
  Nat.le_trans (gain (run s t) n k hk) (cover ha)

end LangtonsAnt.RangePower.Profile
