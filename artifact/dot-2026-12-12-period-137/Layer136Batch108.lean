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

private theorem leaf315 : ((cache_0_1_0_9_3_15).take 31).good := (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l)))

theorem Exact136SmallJob315 : ((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 9).drop 4).drop 2).take 1).step).take 31).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_3_correct]
  rw [cache_0_1_0_9_3_15_correct]
  exact leaf315

private theorem leaf316 : (((cache_0_1_0_9_3_15).drop 31).take 15).good := (b 7 (b 3 l l) (b 4 l (b 2 l (b 1 l (d (b 3 l (b 1 l l)))))))

theorem Exact136SmallJob316 : (((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 9).drop 4).drop 2).take 1).step).drop 31).take 15).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_3_correct]
  rw [cache_0_1_0_9_3_15_correct]
  exact leaf316

private theorem leaf317 : ((((cache_0_1_0_9_3_15).drop 31).drop 15).take 8).good := (b 4 (b 2 l (b 1 (d (b 2 l (b 1 l (d (b 6 l l))))) l)) l)

theorem Exact136SmallJob317 : ((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 9).drop 4).drop 2).take 1).step).drop 31).drop 15).take 8).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_3_correct]
  rw [cache_0_1_0_9_3_15_correct]
  exact leaf317

end LangtonsAnt.RankPorts.ChartWork
