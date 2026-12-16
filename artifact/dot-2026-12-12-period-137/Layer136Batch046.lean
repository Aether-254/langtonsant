import CacheLayer136d3

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf357 : (((cache_1_0_15).take 4).drop 2).good := (b 1 (d (b 4 l l)) (d (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l)))))

theorem Exact136SmallJob357 : ((((((((((p136_1).take 1).step).drop 8).drop 4).drop 2).drop 1).step).take 4).drop 2).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_15_correct]
  exact leaf357

private theorem leaf358 : ((cache_1_0_15).drop 4).good := (b 2 (b 1 l l) (b 1 l l))

theorem Exact136SmallJob358 : (((((((((p136_1).take 1).step).drop 8).drop 4).drop 2).drop 1).step).drop 4).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_15_correct]
  exact leaf358

private theorem leaf361 : ((((cache_1_1_0).take 5).take 2).drop 1).good := l

theorem Exact136SmallJob361 : (((((((((p136_1).drop 1).step).take 2).take 1).step).take 5).take 2).drop 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_0_correct]
  exact leaf361

private theorem leaf362 : (((cache_1_1_0).take 5).drop 2).good := l

theorem Exact136SmallJob362 : ((((((((p136_1).drop 1).step).take 2).take 1).step).take 5).drop 2).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_0_correct]
  exact leaf362

end LangtonsAnt.RankPorts.ChartWork
