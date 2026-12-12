import DwellPaint

/-! Growth of the exact total-site estimate with denominators cleared. -/

namespace LangtonsAnt.S120.Dwell

set_option maxRecDepth 4096 in
theorem weight_growth (k : Nat) : 3 * (Motif.weight k * 6^k) ≤ 5 * 11^k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 | 3 | 4 => decide +kernel
    | n+5 =>
      have ha := ih n (by omega)
      have hb := ih (n+3) (by omega)
      rw [Nat.pow_add, Nat.pow_add, show 6^3 = 216 by decide,
          show 11^3 = 1331 by decide, ← Nat.mul_assoc (Motif.weight (n+3)),
          ← Nat.mul_assoc 5] at hb
      rw [Nat.pow_add, Nat.pow_add, show 6^5 = 7776 by decide,
          show 11^5 = 161051 by decide, ← Nat.mul_assoc (Motif.weight (n+5)),
          ← Nat.mul_assoc 5, Motif.weight.eq_6, Nat.add_mul,
          Nat.mul_assoc 3 (Motif.weight (n+3)), Nat.mul_assoc 2]
      omega

theorem weights_growth (q : Nat) :
    tot q Motif.weight * 6^q + 2 * 6^q ≤ 2 * 11^q := by
  induction q with
  | zero => decide
  | succ q ih =>
    have h := weight_growth q
    rw [tot_succ, Nat.pow_succ, Nat.pow_succ, Nat.add_mul,
      ← Nat.mul_assoc (tot q Motif.weight), ← Nat.mul_assoc (Motif.weight q)]
    omega

theorem hamming_growth {s : State} {N q : Nat} {B : Int} {cs : List Point}
    (hs : inside s N B q) (h : CoversAll s N cs) :
    (N + 7*q + 4*(cs.length+12)) * 6^q ≤ 4 * ((cs.length+12) * 11^q) := by
  have ha := Nat.mul_le_mul_right (6^q) (hamming_bound hs h)
  rw [Nat.mul_assoc 2, Nat.mul_assoc (cs.length+12)] at ha
  have hb := Nat.mul_le_mul_left (cs.length+12) (weights_growth q)
  rw [Nat.mul_add, Nat.mul_left_comm (cs.length+12) 2, Nat.mul_left_comm (cs.length+12) 2] at hb
  rw [Nat.add_mul, Nat.mul_assoc 4]
  omega

end LangtonsAnt.S120.Dwell
