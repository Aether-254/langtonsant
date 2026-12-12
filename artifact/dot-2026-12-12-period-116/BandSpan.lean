import BandCoverage
import RankedBandCheapTop
import RankedBandCheapBottom
import RankedBandDeepTop
import RankedBandDeepBottom

/-!
# A width bound for all periods up to 116

The short and long scans never touch the clock seam. Their interval
of validity covers all periods through 116, not just period 116.
Neither an eventual width hypothesis nor a seed is needed.
-/

namespace LangtonsAnt.RankPorts
open TwoCellDiagonal

namespace Band

theorem atlas_covers : Cover := by
  apply verified_cover
  · intro s; cases s <;> decide +kernel
  · intro s; cases s
    · exact bandCheapBottom
    · exact bandCheapTop

theorem checked_span (w : ShortWord) (hH : w.horizon = horizon) : w.span ≤ 13 := by
  apply verified_span atlas_covers _ w hH
  intro s; cases s
  · exact bandDeepBottom
  · exact bandDeepTop

end Band

theorem bounded_layerWidth_le_thirteen {P : Nat} (hp : P ≤ 116) {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2,-2)) :
    layerWidth P w ≤ 13 := by
  have h₀ : 0 < P := by
    cases P with
    | zero => exact False.elim (drift_two_negTwo_ne_zero hd.symm)
    | succ => omega
  let u : ShortWord := ⟨P,w,h,hd,Band.horizon,hp,0,h₀⟩
  have hn : (layerWidth P w).toNat ≤ 13 := Band.checked_span u rfl
  omega

end LangtonsAnt.RankPorts
