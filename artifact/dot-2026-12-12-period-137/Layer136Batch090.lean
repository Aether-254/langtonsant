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

private theorem leaf314 : ((((cache_0_1_0_9_3).drop 9).drop 4).take 2).good := l

theorem Exact136SmallJob314 : (((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 9).drop 4).take 2).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_3_correct]
  exact leaf314

private theorem leaf319 : (((((cache_0_1_0_9_3).drop 9).drop 4).drop 2).drop 1).good := l

theorem Exact136SmallJob319 : ((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 9).drop 4).drop 2).drop 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_3_correct]
  exact leaf319

private theorem leaf323 : ((cache_0_1_1_1_1).take 32).good := (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l)))

theorem Exact136SmallJob323 : (((((((((((((((p136_0).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).take 3).drop 1).take 1).step).take 32).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_1_correct]
  rw [cache_0_1_1_1_correct]
  rw [cache_0_1_1_1_1_correct]
  exact leaf323

private theorem leaf324 : ((cache_0_1_1_1_1).drop 32).good := (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l)))

theorem Exact136SmallJob324 : (((((((((((((((p136_0).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).take 3).drop 1).take 1).step).drop 32).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_1_correct]
  rw [cache_0_1_1_1_correct]
  rw [cache_0_1_1_1_1_correct]
  exact leaf324

end LangtonsAnt.RankPorts.ChartWork
