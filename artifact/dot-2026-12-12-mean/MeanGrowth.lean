import MeanBounds

/-! The number of drift bits itself has sub-doubling growth. -/

namespace LangtonsAnt.DiagonalStrip.Mean
open S120

theorem cost_step (q : Nat) :
    alphabetCost (q+1) = alphabetCost q + tot (q+1) Motif.envelope := by
  have he : tot q (fun r => Motif.envelope r * (q+1-r)) =
      alphabetCost q + tot q Motif.envelope := by
    rw [alphabetCost, tot_add]
    apply tot_eq
    intro r hr
    rw [show q+1-r = q-r+1 by omega, Nat.mul_succ]
  rw [alphabetCost, tot_succ, he, tot_succ, show q+1-q = 1 by omega, Nat.mul_one]
  omega

theorem cost_growth (q : Nat) :
    25 * (alphabetCost q * 6^q) + 132 * 6^q ≤ 132 * 11^q := by
  induction q with
  | zero => decide
  | succ q ih =>
    have he := Motif.sum_growth (q+1)
    rw [Motif.sum_shifted, Nat.add_mul, Nat.mul_assoc 4, Nat.pow_succ, Nat.pow_succ] at he
    rw [cost_step, Nat.pow_succ, Nat.pow_succ, Nat.add_mul, ← Nat.mul_assoc (alphabetCost q)]
    omega

theorem bits_growth (W : Nat) :
    25 * (bits W * 6^(W/2)) + 132 * 6^(W/2) ≤ 132 * 11^(W/2) := cost_growth _

theorem rate_growth (W : Nat) :
    5 * (periodRate W * 6^(W/2)) + 48 * 6^(W/2) ≤ 48 * 11^(W/2) := by
  have he := Motif.sum_growth (W/2)
  rw [Motif.sum_shifted, Nat.add_mul, Nat.mul_assoc 4] at he
  have hb : periodRate W ≤ 4 * tot (W/2) Motif.envelope := Nat.sub_le _ _
  have hc := Nat.mul_le_mul_right (6^(W/2)) hb
  rw [Nat.mul_assoc 4] at hc
  omega

theorem numerical :
    [10,11,12,13,14,16,18,20,22,24].map (fun W => (bits W, periodRate W)) =
    [(74,154),(74,154),(146,286),(146,286),(282,542),(530,990),(991,1842),
      (1827,3342),(3369,6166),(6165,11182)] := by decide +kernel

theorem span_twelve (s : State) (B : Int) (S : Nat) (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+12) :
    ∃ t p : Nat, ∃ z : Int, 0 < p ∧ z ≠ 0 ∧ z.natAbs ≤ 2^146 ∧
      p ≤ z.natAbs * 286 ∧ p ≤ 2^146*286 ∧
      HighwayFrom s t p (z,-z) ∧ ∀ j, readColor s (t+j+p) = readColor s (t+j) := by
  have h := effective_bounds s B 12 S hf hs
  rw [periodLimit, driftLimit, show bits 12 = 146 by decide +kernel,
    show periodRate 12 = 286 by decide +kernel] at h
  exact h

end LangtonsAnt.DiagonalStrip.Mean
