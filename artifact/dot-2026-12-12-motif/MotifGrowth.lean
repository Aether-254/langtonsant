import MotifPeriod

/-!
# Sub-doubling growth with no asymptotic or real-arithmetic assumptions

The traffic envelope obeys E(k+5)=3E(k+3)+2E(k)+1. Adding one quarter
removes the inhomogeneous term. A rational majorant 11/6 is certified
by 11⁵ > 3·11³·6² + 2·6⁵.
-/

namespace LangtonsAnt.S120.Motif
open Incidence DiagonalMultipleLanes TwoCellDiagonal

theorem tot_skip_two (f : Nat → Nat) (k : Nat) :
    tot (k+2) f = f 0 + f 1 + tot k (fun j => f (j+2)) := by
  induction k with
  | zero =>
    rw [tot_succ, tot_succ]
    change 0 + f 0 + f 1 = f 0 + f 1 + 0
    omega
  | succ k ih =>
    change tot (k+2+1) f = _
    rw [tot_succ, ih, tot_succ]
    omega

theorem envelope_step (k : Nat) : envelope (k+2) = weight (k+2) + envelope k := by
  unfold envelope
  change tot (k+1+2) _ = _
  rw [tot_skip_two]
  simp only [Nat.zero_mod, ite_true, Nat.sub_zero, Nat.reduceMod, Nat.reduceEqDiff, ite_false,
    Nat.add_zero]
  congr 1
  apply tot_eq
  intro j _
  have he : (j+2)%2 = j%2 := by omega
  rw [he, Nat.add_sub_add_right]

theorem envelope_rec (k : Nat) :
    envelope (k+5) = 3 * envelope (k+3) + 2 * envelope k + 1 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 | 1 => decide +kernel
    | n+2 =>
      have he := ih n (by omega)
      change envelope (n+7) = 3 * envelope (n+5) + 2 * envelope (n+2) + 1
      have h7 : envelope (n+7) = weight (n+7) + envelope (n+5) := envelope_step (n+5)
      have h5 : envelope (n+5) = weight (n+5) + envelope (n+3) := envelope_step (n+3)
      have hw : weight (n+7) = 3 * weight (n+5) + 2 * weight (n+2) := weight.eq_6 (n+2)
      have h2 := envelope_step n
      omega

def shifted (k : Nat) := 4 * envelope k + 1

theorem shifted_rec (k : Nat) : shifted (k+5) = 3 * shifted (k+3) + 2 * shifted k := by
  unfold shifted
  rw [envelope_rec]
  omega

set_option maxRecDepth 4096 in
theorem envelope_growth (k : Nat) : shifted k * 6^k ≤ 8 * 11^k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 | 3 | 4 => decide +kernel
    | n+5 =>
      have ha := ih n (by omega)
      have hb := ih (n+3) (by omega)
      rw [Nat.pow_add, Nat.pow_add, show 6^3 = 216 by decide,
          show 11^3 = 1331 by decide, ← Nat.mul_assoc, ← Nat.mul_assoc] at hb
      rw [Nat.pow_add, Nat.pow_add, show 6^5 = 7776 by decide,
          show 11^5 = 161051 by decide, ← Nat.mul_assoc, ← Nat.mul_assoc, shifted_rec,
          Nat.add_mul, Nat.mul_assoc 3, Nat.mul_assoc 2]
      omega

theorem sum_growth (q : Nat) :
    5 * (tot q shifted * 6^q) + 48 * 6^q ≤ 48 * 11^q := by
  induction q with
  | zero => decide
  | succ q ih =>
    have h := envelope_growth q
    rw [tot_succ, Nat.pow_succ, Nat.pow_succ, Nat.add_mul,
      ← Nat.mul_assoc (tot q shifted), ← Nat.mul_assoc (shifted q)]
    omega

theorem sum_shifted (q : Nat) : tot q shifted = 4 * tot q envelope + q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [tot_succ, ih, tot_succ, shifted]
    omega

/-- For span 2q the bound is P/m + q + 2 ≤ (48/5)((11/6)^q - 1).
All arithmetic in the actual statement is over natural numbers. -/
theorem period_growth {P m q : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    (hs : topLayer P w - botLayer P w = ↑(2*q : Nat)) :
    5 * ((P + 2*m + m*q) * 6^q) + 48 * (m * 6^q) ≤ 48 * (m * 11^q) := by
  have ha : P + 2*m + m*q ≤ m * tot q shifted := by
    rw [sum_shifted, Nat.mul_add, Nat.mul_left_comm m 4]
    exact Nat.add_le_add_right (period_half h hm hd hs) _
  have hb := Nat.mul_le_mul_right (6^q) ha
  rw [Nat.mul_assoc m] at hb
  have hc := Nat.mul_le_mul_left m (sum_growth q)
  rw [Nat.mul_add, Nat.mul_left_comm m 5, Nat.mul_left_comm m 48, Nat.mul_left_comm m 48] at hc
  omega

end LangtonsAnt.S120.Motif
