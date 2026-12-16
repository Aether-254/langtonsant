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

private theorem leaf309 : ((((cache_0_1_0_9_3_7).drop 189).take 95).drop 47).good := (b 24 (b 12 (b 6 l l) (b 6 l l)) (b 12 (b 6 l l) (b 6 l l)))

theorem Exact136SmallJob309 : (((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 9).drop 4).drop 2).drop 1).take 1).step).drop 189).take 95).drop 47).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_3_correct]
  rw [cache_0_1_0_9_3_7_correct]
  exact leaf309

private theorem leaf310 : ((((cache_0_1_0_9_3_7).drop 189).drop 95).take 47).good := (b 23 (b 11 (b 5 l l) (b 6 l l)) (b 12 (b 6 l l) (b 6 l l)))

theorem Exact136SmallJob310 : (((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 9).drop 4).drop 2).drop 1).take 1).step).drop 189).drop 95).take 47).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_3_correct]
  rw [cache_0_1_0_9_3_7_correct]
  exact leaf310

private theorem leaf311 : ((((cache_0_1_0_9_3_7).drop 189).drop 95).drop 47).good := (b 24 (b 12 (b 6 l l) (b 6 l l)) (b 12 (b 6 l l) (b 6 l l)))

theorem Exact136SmallJob311 : (((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 9).drop 4).drop 2).drop 1).take 1).step).drop 189).drop 95).drop 47).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_3_correct]
  rw [cache_0_1_0_9_3_7_correct]
  exact leaf311

end LangtonsAnt.RankPorts.ChartWork
