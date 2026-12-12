import PaddedBounds
import RankedSevenTop
import RankedSevenBottom

namespace LangtonsAnt.RankPorts
open TwoCellDiagonal

theorem short_layerWidth_le_thirteen {P : Nat} (hp : P < 104) {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2,-2)) :
    layerWidth P w ≤ 13 := by
  have h₀ : 0 < P := by
    cases P with
    | zero => exact False.elim (drift_two_negTwo_ne_zero hd.symm)
    | succ => omega
  have he := period_mod_four_eq_zero h hd
  let u : ShortWord := ⟨P,w,h,hd,Horizon.base,by change P ≤ 104; omega,0,h₀⟩
  have hn : (layerWidth P w).toNat ≤ 13 :=
    Seven.combined (fun s => by cases s; exact Seven.sevenBottom; exact Seven.sevenTop) u
      rfl (show P ≤ 100 by omega)
  omega

end LangtonsAnt.RankPorts
