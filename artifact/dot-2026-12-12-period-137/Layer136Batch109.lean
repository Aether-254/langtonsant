import CacheLayer136d6

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf318 : ((((cache_0_1_0_9_3_15).drop 31).drop 15).drop 8).good := (b 4 l (b 2 l (b 1 l (d (b 3 (b 1 l (b 1 l (d (b 23 (b 11 (b 5 l l) (b 6 l l)) (b 11 (b 5 l l) (b 6 l l)))))) (b 1 l (b 1 (d (b 7 l l)) l)))))))

theorem Exact136SmallJob318 : ((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 9).drop 4).drop 2).take 1).step).drop 31).drop 15).drop 8).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_3_correct]
  rw [cache_0_1_0_9_3_15_correct]
  exact leaf318

private theorem leaf390 : ((cache_1_1_1_1_11_2).take 6).good := (b 3 (b 1 (d (b 5 l l)) l) l)

theorem Exact136SmallJob390 : (((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).take 5).drop 2).take 1).step).take 6).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_2_correct]
  exact leaf390

end LangtonsAnt.RankPorts.ChartWork
