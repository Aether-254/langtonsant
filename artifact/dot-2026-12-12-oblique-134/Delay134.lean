import DelayWidth
import DelayEleven
import ElevenCertified

/-! # The oblique three-by-one pair requires period at least 138 -/
namespace LangtonsAnt.RankPorts.Delay

theorem no_three_one {P : Nat} {w : Nat → Bool}
    (hp : P ≤ 134) (hc : ConsistentWord P w) (q : Bool)
    (hd : wordDrift P w = if q then (3,-1) else (3,1)) : False :=
  checked.no_three_one Oblique.Eleven.checked hp hc q hd

theorem three_one_min {P : Nat} {w : Nat → Bool}
    (hc : ConsistentWord P w) (q : Bool)
    (hd : wordDrift P w = if q then (3,-1) else (3,1)) : 138 ≤ P := by
  by_cases h : 138 ≤ P
  · exact h
  have hv : wordDrift P w = vector q := by rw [hd]; cases q <;> rfl
  have hp := (Word.mk P w q hc hv (by omega)).period
  change P % 4 = 2 at hp
  exact False.elim (no_three_one (by omega) hc q hd)

end LangtonsAnt.RankPorts.Delay
