import SightCoverage
import RankedSightCheapTop
import RankedSightCheapBottom
import RankedSightDeepTop
import RankedSightDeepBottom

/-!
# A width bound for all periods up to 124

The short and long scans never touch the clock seam. Their interval
of validity covers all periods through 124, not just period 124.
Neither an eventual width hypothesis nor a seed is needed.
-/

namespace LangtonsAnt.RankPorts
open TwoCellDiagonal

namespace Sight

theorem atlas_covers : Cover := by
  apply verified_cover
  · intro s; cases s <;> decide +kernel
  · intro s; cases s
    · exact sightCheapBottom
    · exact sightCheapTop

theorem checked_span (w : ShortWord) (hH : w.horizon = horizon) : w.span ≤ 13 := by
  apply verified_span atlas_covers _ w hH
  intro s; cases s
  · exact sightDeepBottom
  · exact sightDeepTop

end Sight

theorem sight_layerWidth_le_thirteen {P : Nat} (hp : P ≤ 124) {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2,-2)) :
    layerWidth P w ≤ 13 := by
  have h₀ : 0 < P := by
    cases P with
    | zero => exact False.elim (drift_two_negTwo_ne_zero hd.symm)
    | succ => omega
  let u : ShortWord := ⟨P,w,h,hd,Sight.horizon,hp,0,h₀⟩
  have hn : (layerWidth P w).toNat ≤ 13 := Sight.checked_span u rfl
  omega

end LangtonsAnt.RankPorts
