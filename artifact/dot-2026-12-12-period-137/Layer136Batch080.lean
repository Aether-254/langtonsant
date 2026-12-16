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

private theorem leaf098 : ((((((((cache_0_1_0_9_0).drop 109).take 55).take 27).take 13).drop 6).drop 3).drop 2).good := l

theorem Exact136SmallJob098 : (((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).take 55).take 27).take 13).drop 6).drop 3).drop 2).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  exact leaf098

private theorem leaf099 : (((((cache_0_1_0_9_0).drop 109).take 55).take 27).drop 13).good := (b 7 l l)

theorem Exact136SmallJob099 : ((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).take 55).take 27).drop 13).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  exact leaf099

private theorem leaf100 : ((((cache_0_1_0_9_0).drop 109).take 55).drop 27).good := (b 14 (b 7 l l) (b 7 l l))

theorem Exact136SmallJob100 : (((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).take 55).drop 27).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  exact leaf100

private theorem leaf101 : (((((cache_0_1_0_9_0).drop 109).drop 55).take 27).take 13).good := (b 6 l l)

theorem Exact136SmallJob101 : ((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).take 27).take 13).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  exact leaf101

end LangtonsAnt.RankPorts.ChartWork
