import CacheLayer136d7

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf291 : ((cache_0_1_0_9_2_77_0).drop 73).good := (b 36 (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l))) (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 5 l l))))

theorem Exact136SmallJob291 : ((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 73).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  rw [cache_0_1_0_9_2_77_correct]
  rw [cache_0_1_0_9_2_77_0_correct]
  exact leaf291

private theorem leaf294 : ((cache_0_1_0_9_2_77_3).take 33).good := (b 16 (b 8 (b 4 l l) (b 4 l (b 2 l l))) (b 8 (b 4 l l) (b 4 l l)))

theorem Exact136SmallJob294 : ((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 33).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  rw [cache_0_1_0_9_2_77_correct]
  rw [cache_0_1_0_9_2_77_3_correct]
  exact leaf294

end LangtonsAnt.RankPorts.ChartWork
