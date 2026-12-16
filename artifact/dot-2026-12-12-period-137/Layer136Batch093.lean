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

private theorem leaf385 : ((cache_1_1_1_1_9).take 34).good := (b 17 (b 8 (b 4 (b 2 l (b 1 (d (b 4 l l)) l)) l) (b 4 l (b 2 l l))) (b 8 (b 4 l l) (b 4 (b 2 l (b 1 (d (b 4 l l)) l)) l)))

theorem Exact136SmallJob385 : ((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).take 34).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_9_correct]
  exact leaf385

private theorem leaf386 : (((cache_1_1_1_1_9).drop 34).take 17).good := (b 8 (b 4 (b 2 (b 1 (d (b 6 (b 3 l l) (b 3 l l))) (d (b 7 l (b 4 l (b 2 l l))))) (b 1 l (d (b 3 l l)))) (b 2 l l)) (b 4 l l))

theorem Exact136SmallJob386 : (((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).drop 34).take 17).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_9_correct]
  exact leaf386

private theorem leaf387 : (((cache_1_1_1_1_9).drop 34).drop 17).good := (b 9 (b 4 l l) (b 4 l l))

theorem Exact136SmallJob387 : (((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).drop 34).drop 17).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_9_correct]
  exact leaf387

end LangtonsAnt.RankPorts.ChartWork
