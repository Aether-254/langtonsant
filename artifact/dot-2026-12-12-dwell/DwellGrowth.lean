import DwellSegment

/-! Explicit finite-span and growth corollaries. -/

namespace LangtonsAnt.S120.Dwell
open Incidence

variable {s : State} {N R q W : Nat} {B X : Int}

theorem bill_le (R k : Nat) : bill R k ≤ (2*R+6) * Motif.envelope k := by
  have ha := Nat.mul_le_mul_left R (allWeights_le k)
  rw [← Nat.mul_assoc, Nat.mul_comm R 2] at ha
  rw [Nat.add_mul]
  exact Nat.add_le_add ha (Nat.mul_le_mul_left _ (weight_le k))

def cap (q R : Nat) := 4 * tot q (bill R) - 7*q

theorem cap_le (q R : Nat) : cap q R + 7*q ≤ (2*R+6) * (4 * tot q Motif.envelope) := by
  have h := tot_le (P := q) (fun k _ => bill_le R k)
  rw [← tot_mul] at h
  have h1 : q*2 ≤ tot q (bill R) := by
    rw [← tot_const]
    apply tot_le
    intro k _
    have h2 : 1 ≤ Motif.weight k := weight_mono (Nat.zero_le k)
    unfold bill
    omega
  rw [Nat.mul_left_comm (2*R+6) 4]
  unfold cap
  omega

/-- Sub-doubling bound with all denominators cleared.
Equivalently cap + (2R+13)q ≤ (48/5)(2R+6)((11/6)^q−1). -/
theorem cap_growth (q R : Nat) :
    5 * ((cap q R + (2*R+13)*q) * 6^q) + 48 * ((2*R+6) * 6^q) ≤
      48 * ((2*R+6) * 11^q) := by
  have h : cap q R + (2*R+13)*q ≤ (2*R+6) * tot q Motif.shifted := by
    rw [Motif.sum_shifted, Nat.mul_add, show 2*R+13 = (2*R+6)+7 by omega,
      Nat.add_mul (2*R+6) 7]
    have hh := cap_le q R
    omega
  have hb := Nat.mul_le_mul_right (6^q) h
  rw [Nat.mul_assoc (2*R+6)] at hb
  have hc := Nat.mul_le_mul_left (2*R+6) (Motif.sum_growth q)
  rw [Nat.mul_add, Nat.mul_left_comm (2*R+6) 5, Nat.mul_left_comm (2*R+6) 48,
    Nat.mul_left_comm (2*R+6) 48] at hc
  omega

theorem dwell_bound
    (hs : ∀ i, i ≤ N → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B + W)
    (h : Covers s N R) : N ≤ cap ((W+1)/2) R := by
  have hi : ∀ i, i ≤ N → B ≤ weight (run s i).pos ∧
      weight (run s i).pos ≤ B + 2 * (↑((W+1)/2 : Nat) : Int) := by
    intro i ih
    have h0 := hs i ih
    omega
  have hd := segment_bound hi h
  unfold cap
  omega

theorem rectangle_dwell
    (hs : ∀ i, i ≤ N → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B + W)
    (hx : ∀ i, i < N → X ≤ (run s i).pos.1 ∧ (run s i).pos.1 < X + R) :
    N ≤ cap ((W+1)/2) R :=
  dwell_bound hs (covers_of_range hx)

theorem forced_exit
    (hs : ∀ i, B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B + W)
    (X : Int) (R : Nat) :
    ∃ i, i ≤ cap ((W+1)/2) R ∧ ((run s i).pos.1 < X ∨ X + R ≤ (run s i).pos.1) := by
  apply Classical.byContradiction
  intro he
  let n := cap ((W+1)/2) R
  have hx (i : Nat) (hi : i < n+1) :
      X ≤ (run s i).pos.1 ∧ (run s i).pos.1 < X + R := by
    have hh : ¬ ((run s i).pos.1 < X ∨ X + R ≤ (run s i).pos.1) :=
      fun h => he ⟨i, Nat.le_of_lt_succ hi, h⟩
    omega
  exact (Nat.not_succ_le_self n) (rectangle_dwell (fun i _ => hs i) hx)

theorem cap_eq (q R : Nat) :
    cap q R = 4 * (R * tot q allWeights + 6 * tot q Motif.weight) - 7*q := by
  rw [tot_mul, tot_mul, tot_add]
  rfl

theorem cap_six (R : Nat) : cap 6 R = 444 * R + 1206 := by
  rw [cap_eq, show tot 6 allWeights = 111 by decide +kernel,
    show tot 6 Motif.weight = 52 by decide +kernel]
  omega

end LangtonsAnt.S120.Dwell
