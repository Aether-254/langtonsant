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

private theorem leaf405 : ((cache_1_1_1_1_11_9_1).take 15).good := (b 7 (b 3 (b 1 (d (b 13 (b 6 l (b 3 l l)) (b 7 (b 3 l l) l))) l) (b 2 (b 1 l (d (b 4 l l))) l)) (b 4 l (b 2 (b 1 l (d (b 10 (b 5 l l) (b 5 l l)))) l)))

theorem Exact136SmallJob405 : ((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).take 2).drop 1).step).take 15).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_1_correct]
  exact leaf405

private theorem leaf406 : ((cache_1_1_1_1_11_9_1).drop 15).good := (b 7 (b 3 (b 1 (d l) l) (b 2 l l)) (b 4 (b 2 l (b 1 (d l) l)) (b 2 (b 1 (d (b 6 l l)) l) (b 1 l (d (b 4 l l))))))

theorem Exact136SmallJob406 : ((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).take 2).drop 1).step).drop 15).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_1_correct]
  exact leaf406

end LangtonsAnt.RankPorts.ChartWork
