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

private theorem leaf034 : ((cache_0_0_5_9_3).drop 55).good := (b 28 (b 14 (b 7 l l) (b 7 l l)) (b 14 (b 7 l l) (b 7 l l)))

theorem Exact136SmallJob034 : ((((((((((((((((((p136_0).take 1).step).take 8).drop 4).take 2).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 6).drop 3).take 1).step).drop 55).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_5_correct]
  rw [cache_0_0_5_9_correct]
  rw [cache_0_0_5_9_3_correct]
  exact leaf034

private theorem leaf052 : ((cache_0_0_10_9_5).take 55).good := (b 27 (b 13 (b 6 l l) (b 7 l l)) (b 14 (b 7 l l) (b 7 l l)))

theorem Exact136SmallJob052 : (((((((((((((((((((p136_0).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 6).drop 3).drop 1).drop 1).step).take 55).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_10_correct]
  rw [cache_0_0_10_9_correct]
  rw [cache_0_0_10_9_5_correct]
  exact leaf052

private theorem leaf053 : ((cache_0_0_10_9_5).drop 55).good := (b 28 (b 14 (b 7 l l) (b 7 l l)) (b 14 (b 7 l l) (b 7 l l)))

theorem Exact136SmallJob053 : (((((((((((((((((((p136_0).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 6).drop 3).drop 1).drop 1).step).drop 55).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_10_correct]
  rw [cache_0_0_10_9_correct]
  rw [cache_0_0_10_9_5_correct]
  exact leaf053

end LangtonsAnt.RankPorts.ChartWork
