import IncidencePeriod

/-! An entirely integral exponential estimate; no real-number library is required.
The ratio 75/34 works since 75³ - 2·75²·34 - 34³ = 71 > 0. -/

namespace LangtonsAnt.S120.Incidence
open DiagonalMultipleLanes TwoCellDiagonal

set_option maxRecDepth 4000 in
theorem cap_growth (k : Nat) : (cap k + 1) * 34^k ≤ 2 * 75^k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 => decide
    | k+3 =>
      have a := ih k (by omega)
      have b := ih (k+2) (by omega)
      have c : cap (k+3) + 1 ≤ 2*(cap (k+2)+1) + (cap k+1) := by
        rw [cap]
        split <;> omega
      have d := Nat.mul_le_mul_right (34^k) c
      rw [Nat.add_mul (2*(cap (k+2)+1)), Nat.mul_assoc 2] at d
      rw [Nat.pow_add, Nat.pow_add, show 34^2 = 1156 by decide,
          show 75^2 = 5625 by decide, ← Nat.mul_assoc, ← Nat.mul_assoc] at b
      rw [Nat.pow_add, Nat.pow_add, show 34^3 = 39304 by decide,
          show 75^3 = 421875 by decide, ← Nat.mul_assoc, ← Nat.mul_assoc]
      omega

theorem sum_growth (q : Nat) :
    41 * (tot q cap * 34^q) + 68 * 34^q ≤ 68 * 75^q := by
  induction q with
  | zero => decide
  | succ q ih =>
    have h := cap_growth q
    rw [Nat.add_mul, Nat.one_mul] at h
    rw [tot_succ, Nat.pow_succ, Nat.pow_succ, Nat.add_mul,
      ← Nat.mul_assoc (tot q cap), ← Nat.mul_assoc (cap q)]
    omega

/-- In particular, for all half-spans q,
`P/m + 2 ≤ (272/41) ((75/34)^q - 1)`, with no divisions in the statement. -/
theorem period_growth {P m q : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hm : 0 < m) (hd : wordDrift P w = diagDrift m)
    (hs : topLayer P w - botLayer P w = ↑(2*q : Nat)) :
    41 * ((P + 2*m) * 34^q) + 272 * (m * 34^q) ≤ 272 * (m * 75^q) := by
  have ha := Nat.mul_le_mul_right (34^q) (period_half h hm hd hs)
  rw [Nat.mul_assoc 4, Nat.mul_assoc m] at ha
  have hb := Nat.mul_le_mul_left m (sum_growth q)
  rw [Nat.mul_add, Nat.mul_left_comm m 41, Nat.mul_left_comm m 68, Nat.mul_left_comm m 68] at hb
  omega

end LangtonsAnt.S120.Incidence
