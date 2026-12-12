import S122ExtremalLedger
import BP163TightStrip

/-!
# Periodic cut ledger at the attained minimum width

BP162/BP163 give the sharp width and boundary geometry of minimal strips
without assuming periodicity. Here we apply the cut ledger to the
periodic case, where the two boundary port streams also admit exact
counting in one period. No recurrence is asserted for arbitrary tails.
-/

namespace LangtonsAnt.S120

open DiagonalMultipleLanes TwoCellDiagonal

variable {P m : Nat} {w : Nat → Bool}

theorem width_ten_profile_cap (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hwidth : layerWidth P w ≤ 10) :
    layerWidth P w = 10 ∧
    P + 2*m ≤ 4 * (wallFlow false P w 1 + 3*wallFlow false P w 2 +
      10*wallFlow true P w 2 + wallFlow true P w 0 + m) := by
  have hv : layer (wordDrift P w) = 0 := by rw [hd, layer_diagDrift]
  have he := WhiteBarrier.ten_le_width h hv
  have hw : layerWidth P w = 10 := by omega
  exact ⟨hw, span_ten_profile_cap h hm hd hw⟩

theorem width_ten_near_cap_rims (h : ConsistentWord P w) (hm : 0 < m)
    (hd : wordDrift P w = diagDrift m) (hwidth : layerWidth P w ≤ 10)
    (hnear : 330*m < P+12) :
    SaturatedRim false m P w ∧ SaturatedRim true m P w :=
  span_ten_near_cap_rims h hm hd (width_ten_profile_cap h hm hd hwidth).1 hnear

end LangtonsAnt.S120
