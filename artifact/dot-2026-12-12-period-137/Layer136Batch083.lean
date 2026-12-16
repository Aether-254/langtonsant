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

private theorem leaf270 : (((((cache_0_1_0_9_0).drop 109).drop 55).drop 27).drop 14).good := (b 7 l l)

theorem Exact136SmallJob270 : ((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).drop 14).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  exact leaf270

private theorem leaf271 : ((cache_0_1_0_9_1).take 9).good := (b 4 (b 2 l l) (b 2 l (b 1 l (b 1 (d (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l)))) l))))

theorem Exact136SmallJob271 : (((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).drop 1).step).take 9).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_1_correct]
  exact leaf271

private theorem leaf272 : ((cache_0_1_0_9_1).drop 9).good := (b 4 l (b 2 (b 1 (d (b 7 l (b 4 l l))) l) (b 1 (d (b 13 (b 6 l l) (b 7 l l))) l)))

theorem Exact136SmallJob272 : (((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).drop 1).step).drop 9).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_1_correct]
  exact leaf272

end LangtonsAnt.RankPorts.ChartWork
