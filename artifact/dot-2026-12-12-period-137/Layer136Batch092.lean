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

private theorem leaf380 : ((cache_1_1_1_1_3).take 50).good := (b 25 (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 12 (b 6 l l) (b 6 (b 3 l l) (b 3 l l))))

theorem Exact136SmallJob380 : ((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).drop 3).take 1).step).take 50).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_3_correct]
  exact leaf380

private theorem leaf381 : ((cache_1_1_1_1_3).drop 50).good := (b 25 (b 12 (b 6 (b 3 l l) l) (b 6 l (b 3 l l))) (b 12 (b 6 l l) (b 6 l l)))

theorem Exact136SmallJob381 : ((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).drop 3).take 1).step).drop 50).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_3_correct]
  exact leaf381

end LangtonsAnt.RankPorts.ChartWork
