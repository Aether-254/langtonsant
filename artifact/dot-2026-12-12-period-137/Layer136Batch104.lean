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

private theorem leaf299 : ((cache_0_1_0_9_3_3).drop 58).good := (b 29 (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 4 l l))) (b 15 (b 7 l (b 4 l l)) (b 7 (b 3 l l) (b 4 l (b 2 (b 1 (d (b 5 (b 2 l (b 1 l (b 1 l (d l)))) l)) l) l)))))

theorem Exact136SmallJob299 : ((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 9).take 4).drop 2).drop 1).step).drop 58).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_3_correct]
  rw [cache_0_1_0_9_3_3_correct]
  exact leaf299

private theorem leaf301 : ((cache_0_1_0_9_3_5).take 52).good := (b 26 (b 13 (b 6 l l) (b 6 l (b 3 l l))) (b 13 (b 6 l l) (b 6 l l)))

theorem Exact136SmallJob301 : ((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 9).drop 4).take 2).drop 1).step).take 52).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_3_correct]
  rw [cache_0_1_0_9_3_5_correct]
  exact leaf301

end LangtonsAnt.RankPorts.ChartWork
