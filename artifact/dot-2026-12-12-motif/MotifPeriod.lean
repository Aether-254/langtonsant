import MotifEnvelope
import IncidencePeriod

/-! Count the odd-depth east cuts by reflection. The half-sum needs
no monotonicity premise on the envelope, so it applies to other
pointwise cut bounds as well. -/

namespace LangtonsAnt.S120.Motif
open Incidence DiagonalMultipleLanes TwoCellDiagonal

variable {P m q : Nat} {w : Nat → Bool}

theorem half_of_bound (bound : Nat → Nat)
    (hf : ∀ t k, wallFlow t P w k ≤ bound k * m) (h : ConsistentWord P w) (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = ↑(2*q : Nat)) :
    counted P (east w) ≤ m * tot q bound := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  let f := fun j k => if reflectOdd q k = j then m * bound k else 0
  refine Nat.le_trans (east_le_odd_flow h hv hs) ?_
  refine Nat.le_trans (m := tot (2*q) (fun j => tot q (f j))) ?_ ?_
  · apply tot_le
    intro j hj
    split
    · rename_i he
      by_cases hj' : j < q
      · refine Nat.le_trans (hf false j) ?_
        have heq : bound j * m = f j j := by simp [f, reflectOdd, he, Nat.mul_comm]
        rw [heq]
        exact le_tot hj'
      · have hk : 2*q - 1 - j < q := by omega
        rw [wallFlow_eq_opposite hv hs hj]
        refine Nat.le_trans (hf true _) ?_
        have heq : bound (2*q-1-j) * m = f j (2*q-1-j) := by
          have hpar : (2*q-1-j)%2 ≠ 1 := by omega
          have hinv : 2*q-1-(2*q-1-j) = j := by omega
          simp [f, reflectOdd, hpar, hinv]
          exact Nat.mul_comm _ _
        rw [heq]
        exact le_tot hk
    · exact Nat.zero_le _
  · rw [tot_swap, tot_mul]
    apply tot_le
    intro k _
    dsimp only [f]
    rw [one_term]
    split <;> omega

/-- A uniform, drift-sensitive period bound for all consistent words
with displacement `(m,-m)` and half-span `q`. -/
theorem period_half (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = ↑(2*q : Nat)) :
    P + 2*m ≤ 4 * (m * tot q envelope) :=
  (east_period h hd).symm ▸ Nat.mul_le_mul_left 4 (half_of_bound envelope (fun t => flow_cap t h hm hd) h hd hs)

theorem period_cap (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) {s : Nat} (hs : topLayer P w - botLayer P w = s) :
    P + 2*m ≤ 4 * (m * tot (s/2) envelope) := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  have ha := botLayer_odd_of_layer_zero h hv
  have hb := topLayer_odd_of_layer_zero h hv
  exact period_half h hm hd (by omega)

theorem span_8 (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 8) :
    P ≤ 78*m := by
  have hb := period_half (q := 4) h hm hd hs
  rw [show tot 4 envelope = 20 by decide +kernel] at hb
  omega

theorem span_10 (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 10) :
    P ≤ 154*m := by
  have hb := period_half (q := 5) h hm hd hs
  rw [show tot 5 envelope = 39 by decide +kernel] at hb
  omega

theorem span_12 (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 12) :
    P ≤ 286*m := by
  have hb := period_half (q := 6) h hm hd hs
  rw [show tot 6 envelope = 72 by decide +kernel] at hb
  omega

theorem span_14 (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 14) :
    P ≤ 542*m := by
  have hb := period_half (q := 7) h hm hd hs
  rw [show tot 7 envelope = 136 by decide +kernel] at hb
  omega

theorem span_16 (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 16) :
    P ≤ 990*m := by
  have hb := period_half (q := 8) h hm hd hs
  rw [show tot 8 envelope = 248 by decide +kernel] at hb
  omega

theorem span_18 (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 18) :
    P ≤ 1842*m := by
  have hb := period_half (q := 9) h hm hd hs
  rw [show tot 9 envelope = 461 by decide +kernel] at hb
  omega

theorem span_20 (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 20) :
    P ≤ 3342*m := by
  have hb := period_half (q := 10) h hm hd hs
  rw [show tot 10 envelope = 836 by decide +kernel] at hb
  omega

theorem span_22 (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 22) :
    P ≤ 6166*m := by
  have hb := period_half (q := 11) h hm hd hs
  rw [show tot 11 envelope = 1542 by decide +kernel] at hb
  omega

theorem span_24 (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 24) :
    P ≤ 11182*m := by
  have hb := period_half (q := 12) h hm hd hs
  rw [show tot 12 envelope = 2796 by decide +kernel] at hb
  omega

end LangtonsAnt.S120.Motif
