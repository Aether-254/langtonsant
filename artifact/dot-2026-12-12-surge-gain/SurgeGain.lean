import SurgeRange

/-!
# Removing the explicit polynomial denominator

A fixed binary gain 2^k now needs only half the leading quadratic
cutoff in floor(log₂ floor(log₂ n)).
-/

namespace LangtonsAnt.RangePower.Surge
open Mouth.Pocket.Ten (rangeSize)

def cutoff (k : Nat) := (k+3*(k+1).log2+23)^2

private theorem bound (k : Nat) : k < cutoff k := by
  unfold cutoff
  rw [Nat.pow_two]
  have := Nat.le_mul_of_pos_right (k+3*(k+1).log2+23) (by omega : 0<k+3*(k+1).log2+23)
  omega

private theorem room (k q : Nat) (hz : 2*q < cutoff (k+1)) :
    let r := k+3*(k+1).log2+18
    (q+r+6)*(r+2)*2^k ≤ 2^r := by
  let u := k+1
  let d := u.log2
  let r := k+3*d+18
  let M := 30*u
  have hh := Nat.log2_le_self u
  have hu := Nat.log2_le_self (u+1)
  have hm : r+6 ≤ M ∧ 2 ≤ M := by unfold r d M u at *;omega
  have hl : (k+1+3*(k+1+1).log2+23)≤M := by unfold M u at *;omega
  have hb := Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_left hl 2)
  have he := Nat.mul_le_mul_left M hm.2
  rw [Nat.pow_two] at hb
  have hg : (q+r+6)*(r+2) ≤ M^3 := by
    rw [Nat.pow_succ,Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hd : u < 2^(d+1) := (Nat.log2_lt (by unfold u;omega)).mp (Nat.lt_succ_self _)
  rw [Nat.pow_succ] at hd
  have hM : M≤2^6*2^d := by unfold M;change 30*u≤64*2^d;omega
  have hx := Nat.mul_le_mul_right (2^k) (Nat.le_trans hg (Nat.pow_le_pow_left hM 3))
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add] at hx
  change (q+r+6)*(r+2)*2^k ≤ 2^r
  conv => rhs;rw [show r=6*3+d*3+k by unfold r;omega]
  exact hx

theorem gain (s : State) (n k : Nat) (hk : cutoff k ≤ 2*n.log2.log2) :
    n.log2 * 2^k ≤ rangeSize s n := by
  let q := n.log2.log2
  suffices aux : ∀ b k : Nat, 2*q ≤ k+b → cutoff k ≤ 2*q → n.log2 * 2^k ≤ rangeSize s n
    from aux (2*q) k (by omega) hk
  intro b
  induction b with
  | zero =>
    intro k he hh
    have := bound k
    omega
  | succ b ih =>
    intro k he hh
    by_cases hu : cutoff (k+1) ≤ 2*q
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.le_succ k))) (ih (k+1) (by omega) hu)
    let r := k+3*(k+1).log2+18
    have hr : (r+5)*(r+5) ≤ 2*q := by
      unfold cutoff at hh
      rw [Nat.pow_two] at hh
      exact hh
    have ha : (q+r+6)*(r+2)*2^k ≤ 2^r := room k q (by omega)
    have hp := scaled s n r hr
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=r) (by decide : 0<2))
    calc
      _ = (n.log2*2^r)*2^k := by rw [Nat.mul_left_comm,← Nat.mul_assoc]
      _ ≤ ((q+r+6)*(r+2)*rangeSize s n)*2^k := Nat.mul_le_mul_right _ hp
      _ = ((q+r+6)*(r+2)*2^k)*rangeSize s n := by rw [Nat.mul_right_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ ha

theorem gain_window (s : State) (n t k : Nat) (A : List Point)
    (ha : ∀ i, i<n → (run s (t+i)).pos ∈ A) (hk : cutoff k ≤ 2*n.log2.log2) :
    n.log2 * 2^k ≤ A.length :=
  Nat.le_trans (gain (run s t) n k hk) (cover ha)

end LangtonsAnt.RangePower.Surge
