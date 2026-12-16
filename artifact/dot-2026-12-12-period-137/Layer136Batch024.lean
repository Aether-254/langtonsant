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

private theorem leaf041 : (((((cache_0_0).drop 8).take 4).take 2).take 1).good := l

theorem Exact136SmallJob041 : (((((((p136_0).take 1).step).drop 8).take 4).take 2).take 1).good := by
  rw [cache_0_0_correct]
  exact leaf041

private theorem leaf057 : (((((cache_0_0).drop 8).take 4).drop 2).drop 1).good := l

theorem Exact136SmallJob057 : (((((((p136_0).take 1).step).drop 8).take 4).drop 2).drop 1).good := by
  rw [cache_0_0_correct]
  exact leaf057

private theorem leaf058 : (((cache_0_0).drop 8).drop 4).good := l

theorem Exact136SmallJob058 : (((((p136_0).take 1).step).drop 8).drop 4).good := by
  rw [cache_0_0_correct]
  exact leaf058

private theorem leaf329 : ((cache_0_1).drop 2).good := l

theorem Exact136SmallJob329 : ((((p136_0).drop 1).step).drop 2).good := by
  rw [cache_0_1_correct]
  exact leaf329

end LangtonsAnt.RankPorts.ChartWork
