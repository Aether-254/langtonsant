import FarBridge
import FarAllJobs
import DelayNorthTop

/-!
# Oblique words with P ≤ 146 fit in a span of 34

The proof accounts for every phase and uses the same three-layer
vertical edges for both drift signs. No width bound is assumed.
-/
namespace LangtonsAnt.RankPorts.Far
open Delay (tilt)

theorem checked : Checked := by
  intro q s
  cases q <;> cases s
  · exact northBottom_checked
  · exact Delay.delayNorthTop
  · exact southBottom_checked
  · exact southTop_checked

theorem width_thirty_four {P : Nat} {w : Nat → Bool}
    (hp : P ≤ 146) (hc : ConsistentWord P w) (q : Bool)
    (hd : wordDrift P w = if q then (3,-1) else (3,1)) :
    ∃ B : Int, ∀ i, i < P →
      B ≤ tilt q (wordPos w i) ∧ tilt q (wordPos w i) ≤ B+34 :=
  checked.width hp hc q hd

end LangtonsAnt.RankPorts.Far
