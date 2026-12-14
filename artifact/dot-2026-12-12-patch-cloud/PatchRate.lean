import PatchPressure

/-!
# One subexponential fee function for all finite patches

The chosen scale depends only on the number m of allowed sites, not on
the observation length, board, head position or leakage budget.
-/

namespace LangtonsAnt.RangePower.Patch
open Profile (radix exponent top top_ge top_member)
noncomputable section

def scale (m : Nat) := top (fun k => k*(k+2) ≤ m.log2) m.log2

def price (m : Nat) := fee m (scale m)

theorem price_pos (m : Nat) : 0 < price m := fee_pos _ _

variable {m r k : Nat}

theorem scale_max (h : k*(k+2) ≤ m.log2) : k ≤ scale m :=
  top_ge (Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0<k+2)) h) h

theorem scale_spec (m : Nat) :
    scale m*(scale m+2) ≤ m.log2 ∧ m.log2 < (scale m+1)*(scale m+3) := by
  constructor
  · by_cases hs : 0<scale m
    · exact top_member hs
    · rw [show scale m=0 by omega];omega
  · exact Nat.lt_of_not_ge (fun h => Nat.not_succ_le_self _ (scale_max (k:=scale m+1) h))

private theorem cubic (k : Nat) (h : 16≤k) : 4*(k+4)^3 ≤ 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k=15
    · rw [he];decide
    have hh := ih (by omega)
    have hu := Nat.pow_le_pow_left (show 4*(k+1+4)≤5*(k+4) by omega) 3
    rw [Nat.mul_pow,Nat.mul_pow] at hu
    rw [Nat.pow_succ 2]
    omega

private theorem bits (m : Nat) (hm : 0<m) :
    radix m ≤ 2^(m.log2+6) := by
  have hu : m < 2^(m.log2+1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  rw [show m.log2+6=5+(m.log2+1) by omega,Nat.pow_add]
  exact Nat.mul_le_mul_left 32 hu

private theorem size_exp (hm : 0<m) (hk : k*(k+2)≤m.log2) :
    exponent m k * 2^k ≤ 4*m := by
  have hl : 2^(k*(k+2)) ≤ m := (Nat.le_log2 (by omega)).mp hk
  rw [show k*(k+2) = k*(k+1) + k by rw [Nat.mul_succ],Nat.pow_add] at hl
  have he := Nat.le_mul_of_pos_left (2^k) (Nat.pow_pos (n:=k*(k+1)) (by decide : 0<2))
  have hb := Nat.div_mul_le_self (2*m) (2^k)
  unfold exponent
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

theorem price_rate (hm : 0<m) (hk : 16≤scale m) (hr : r ≤ scale m) :
    price m ^ r ≤ 2^m := by
  let k := scale m
  let b := m.log2+6
  have hh := (scale_spec m).2
  have he : b ≤ (k+4)^2 := by
    rw [Nat.pow_two,Nat.add_mul,Nat.mul_add]
    unfold b k
    rw [Nat.add_mul,Nat.mul_add] at hh
    omega
  have hu : 4*(b*r) ≤ 2^k := by
    apply Nat.le_trans _ (cubic k hk)
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul he (Nat.le_trans hr (Nat.le_add_right _ _)))
  have hv := size_exp hm (scale_spec m).1
  have hb : b * (exponent m k * r) ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=k) (by decide : 0<2))
    calc
      _ = (b*r)*(exponent m k*2^k) := by ac_rfl
      _ ≤ (b*r)*(4*m) := Nat.mul_le_mul_left _ hv
      _ = m*(4*(b*r)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hu
  change (radix m ^ exponent m k)^r ≤ _
  rw [←Nat.pow_mul]
  apply Nat.le_trans (Nat.pow_le_pow_left (bits m hm) _)
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) hb

theorem subexponential (r : Nat) :
    ∃ N : Nat, ∀ m ≥ N, price m ^ r ≤ 2^m := by
  let k := r+16
  refine ⟨2^(k*(k+2)),?_⟩
  intro m hm
  have ht := Nat.pow_pos (n:=k*(k+2)) (by decide : 0<2)
  have hs := scale_max ((Nat.le_log2 (by omega : m≠0)).mpr hm)
  exact price_rate (by omega) (by unfold k at hs;omega) (by unfold k at hs;omega)

end
end LangtonsAnt.RangePower.Patch
