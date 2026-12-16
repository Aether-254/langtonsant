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

private theorem leaf024 : ((cache_0_0_2_76_3).drop 52).good := (b 26 (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 6 l l)) (b 13 (b 6 l l) (b 6 l l)))

theorem Exact136SmallJob024 : ((((((((((((((((((((p136_0).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).take 1).step).drop 52).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_2_correct]
  rw [cache_0_0_2_76_correct]
  rw [cache_0_0_2_76_3_correct]
  exact leaf024

private theorem leaf033 : ((cache_0_0_5_9_3).take 55).good := (b 27 (b 13 (b 6 l l) (b 7 l l)) (b 14 (b 7 l l) (b 7 l l)))

theorem Exact136SmallJob033 : ((((((((((((((((((p136_0).take 1).step).take 8).drop 4).take 2).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 6).drop 3).take 1).step).take 55).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_5_correct]
  rw [cache_0_0_5_9_correct]
  rw [cache_0_0_5_9_3_correct]
  exact leaf033

end LangtonsAnt.RankPorts.ChartWork
