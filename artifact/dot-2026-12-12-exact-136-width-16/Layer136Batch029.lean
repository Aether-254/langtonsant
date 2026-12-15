import CacheLayer136d2

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf636 : ((((cache_2_0).drop 8).take 4).drop 2).good := (b 1 (d (b 5 (b 2 l (b 1 l (b 1 l l))) (b 2 l (b 1 (d (b 12 (b 6 l l) (b 6 l l))) (b 1 l (d (b 6 (b 3 l (b 1 l (b 1 l (d (b 10 (b 5 l l) (b 5 l l)))))) (b 3 l (b 1 (d (b 6 l l)) l))))))))) l)

theorem Exact136SmallJob636 : ((((((p136_2).take 1).step).drop 8).take 4).drop 2).good := by
  rw [cache_2_0_correct]
  exact leaf636

private theorem leaf637 : (((cache_2_0).drop 8).drop 4).good := l

theorem Exact136SmallJob637 : (((((p136_2).take 1).step).drop 8).drop 4).good := by
  rw [cache_2_0_correct]
  exact leaf637

private theorem leaf699 : ((cache_2_1).drop 2).good := l

theorem Exact136SmallJob699 : ((((p136_2).drop 1).step).drop 2).good := by
  rw [cache_2_1_correct]
  exact leaf699

end LangtonsAnt.RankPorts.ChartWork
