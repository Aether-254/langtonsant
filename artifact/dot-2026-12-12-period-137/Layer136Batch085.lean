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

private theorem leaf275 : (((((cache_0_1_0_9_2).take 39).drop 19).take 10).drop 5).good := (b 2 (b 1 l (d (b 8 (b 4 l l) (b 4 l l)))) (b 1 (d (b 6 l l)) (b 1 (d (b 12 (b 6 l l) (b 6 l l))) l)))

theorem Exact136SmallJob275 : ((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 39).drop 19).take 10).drop 5).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  exact leaf275

private theorem leaf276 : ((((cache_0_1_0_9_2).take 39).drop 19).drop 10).good := (b 5 l (b 2 (b 1 l (d (b 7 (b 3 l l) (b 3 l l)))) (b 1 (d (b 6 (b 3 l l) (b 3 l l))) l)))

theorem Exact136SmallJob276 : (((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 39).drop 19).drop 10).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  exact leaf276

end LangtonsAnt.RankPorts.ChartWork
