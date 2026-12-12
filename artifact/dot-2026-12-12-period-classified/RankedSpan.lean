import RankedCoverage
import RankedCheapTop
import RankedCheapBottom
import RankedDeepTop
import RankedDeepBottom

/-!
# A width bound at period 104

For every consistent word of period 104 with drift (2,-2), its
transverse span is at most 13. Neither an eventual width bound nor
a purported finite prefix is supplied as a hypothesis.
-/

namespace LangtonsAnt.RankPorts

theorem atlas_covers : cover atlas := by
  apply verified_cover
  · intro s; cases s <;> decide +kernel
  · intro s; cases s
    · exact cheapBottom
    · exact cheapTop

theorem checked_span (w : Word104) : w.span ≤ 13 := by
  apply verified_span atlas_covers _ w
  intro s; cases s
  · exact deepBottom
  · exact deepTop

theorem layerWidth_le_thirteen {w : Nat → Bool}
    (h : ConsistentWord 104 w) (hd : wordDrift 104 w = (2,-2)) :
    layerWidth 104 w ≤ 13 := by
  have hn : (layerWidth 104 w).toNat ≤ 13 := checked_span ⟨w,h,hd⟩
  omega

end LangtonsAnt.RankPorts
