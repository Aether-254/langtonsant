import DelayBridge
import DelaySouthTop
import DelaySouthBottom
import DelayNorthTop
import DelayNorthBottom

/-!
# Oblique words with P ≤ 134 fit in a span of 32

The proof accounts for every phase and uses the same three-layer
vertical edges for both drift signs. No width bound is assumed.
-/
namespace LangtonsAnt.RankPorts.Delay

theorem checked : Checked := by
  intro q s
  cases q <;> cases s
  · exact delayNorthBottom
  · exact delayNorthTop
  · exact delaySouthBottom
  · exact delaySouthTop

theorem width_thirty_two {P : Nat} {w : Nat → Bool}
    (hp : P ≤ 134) (hc : ConsistentWord P w) (q : Bool)
    (hd : wordDrift P w = if q then (3,-1) else (3,1)) :
    ∃ B : Int, ∀ i, i < P →
      B ≤ tilt q (wordPos w i) ∧ tilt q (wordPos w i) ≤ B+32 :=
  checked.width hp hc q hd

end LangtonsAnt.RankPorts.Delay
