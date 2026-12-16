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

private theorem leaf371 : ((cache_1_1_1_0_13).take 66).good := (b 33 (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))) (b 16 (b 8 l l) (b 8 l (b 4 l l))))

theorem Exact136SmallJob371 : ((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).take 5).drop 2).drop 1).drop 1).step).take 66).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_0_correct]
  rw [cache_1_1_1_0_13_correct]
  exact leaf371

private theorem leaf372 : ((cache_1_1_1_0_13).drop 66).good := (b 33 (b 16 (b 8 l l) (b 8 l (b 4 l l))) (b 17 (b 8 l (b 4 l l)) (b 8 l l)))

theorem Exact136SmallJob372 : ((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).take 5).drop 2).drop 1).drop 1).step).drop 66).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_0_correct]
  rw [cache_1_1_1_0_13_correct]
  exact leaf372

end LangtonsAnt.RankPorts.ChartWork
