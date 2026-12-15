import CacheLayer136d5

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf696 : ((cache_2_1_0_9_3).drop 8).good := (b 4 l (b 2 l (b 1 l (d (b 6 (b 3 l (b 1 l (b 1 l (d (d (b 6 l l)))))) (b 3 l (b 1 l (b 1 l (d (b 1 l (b 1 (d (b 7 l l)) l)))))))))))

theorem Exact136SmallJob696 : (((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 8).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_3_correct]
  exact leaf696

end LangtonsAnt.RankPorts.ChartWork
