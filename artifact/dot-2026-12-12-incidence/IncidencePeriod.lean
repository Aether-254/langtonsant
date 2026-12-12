import IncidenceEnvelope

/-!
# Period consequence for every even span

East departures occur only on odd-depth cuts. Exactly one cut of every
reflected pair has odd depth, so the whole half-envelope suffices.
-/

namespace LangtonsAnt.S120.Incidence
open DiagonalMultipleLanes TwoCellDiagonal

variable {P i j k m q : Nat} {w : Nat → Bool}

def reflectOdd (q k : Nat) := if k % 2 = 1 then k else 2*q - 1 - k

theorem one_term (a n b : Nat) :
    tot n (fun j => if a = j then b else 0) = if a < n then b else 0 := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    rw [tot_succ, ih]
    split <;> split <;> split <;> omega

theorem east_half (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = ↑(2*q : Nat)) :
    counted P (east w) ≤ m * tot q cap := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  let f := fun j k => if reflectOdd q k = j then m * cap k else 0
  refine Nat.le_trans (east_le_odd_flow h hv hs) ?_
  refine Nat.le_trans (m := tot (2*q) (fun j => tot q (f j))) ?_ ?_
  · apply tot_le
    intro j hj
    split
    · rename_i he
      by_cases hj' : j < q
      · refine Nat.le_trans (flow_cap false h hm hd j) ?_
        have heq : cap j * m = f j j := by simp [f, reflectOdd, he, Nat.mul_comm]
        rw [heq]
        exact le_tot hj'
      · have hk : 2*q - 1 - j < q := by omega
        rw [wallFlow_eq_opposite hv hs hj]
        refine Nat.le_trans (flow_cap true h hm hd _) ?_
        have heq : cap (2*q-1-j) * m = f j (2*q-1-j) := by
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
    P + 2*m ≤ 4 * (m * tot q cap) :=
  (east_period h hd).symm ▸ Nat.mul_le_mul_left 4 (east_half h hm hd hs)

theorem period_cap (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) {s : Nat} (hs : topLayer P w - botLayer P w = s) :
    P + 2*m ≤ 4 * (m * tot (s/2) cap) := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  have ha := botLayer_odd_of_layer_zero h hv
  have hb := topLayer_odd_of_layer_zero h hv
  exact period_half h hm hd (by omega)

theorem span_8 (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 8) :
    P ≤ 94*m := by
  have hb := period_half (q := 4) h hm hd hs
  rw [show tot 4 cap = 24 by decide +kernel] at hb
  omega

theorem span_10 (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 10) :
    P ≤ 218*m := by
  have hb := period_half (q := 5) h hm hd hs
  rw [show tot 5 cap = 55 by decide +kernel] at hb
  omega

theorem span_12 (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 12) :
    P ≤ 494*m := by
  have hb := period_half (q := 6) h hm hd hs
  rw [show tot 6 cap = 124 by decide +kernel] at hb
  omega

theorem span_14 (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 14) :
    P ≤ 1102*m := by
  have hb := period_half (q := 7) h hm hd hs
  rw [show tot 7 cap = 276 by decide +kernel] at hb
  omega

theorem span_16 (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 16) :
    P ≤ 2446*m := by
  have hb := period_half (q := 8) h hm hd hs
  rw [show tot 8 cap = 612 by decide +kernel] at hb
  omega

theorem span_18 (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 18) :
    P ≤ 5410*m := by
  have hb := period_half (q := 9) h hm hd hs
  rw [show tot 9 cap = 1353 by decide +kernel] at hb
  omega

theorem span_20 (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hs : topLayer P w - botLayer P w = 20) :
    P ≤ 11950*m := by
  have hb := period_half (q := 10) h hm hd hs
  rw [show tot 10 cap = 2988 by decide +kernel] at hb
  omega

end LangtonsAnt.S120.Incidence
