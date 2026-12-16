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

private theorem leaf436 : (((((cache_1_1_1_1_11_9_2).drop 88).drop 44).drop 22).drop 11).good := l

theorem Exact136SmallJob436 : (((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).drop 88).drop 44).drop 22).drop 11).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_2_correct]
  exact leaf436

private theorem leaf439 : ((cache_1_1_1_1_11_9_6).take 53).good := (b 26 (b 13 (b 6 l l) (b 6 l (b 3 (b 1 l (b 1 (d (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 l l))) l)) l))) (b 13 (b 6 l (b 3 l (b 2 l l))) (b 7 l l)))

theorem Exact136SmallJob439 : ((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 4).drop 2).take 1).step).take 53).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_6_correct]
  exact leaf439

private theorem leaf440 : ((cache_1_1_1_1_11_9_6).drop 53).good := (b 26 (b 13 (b 6 (b 3 l l) (b 3 l (b 2 (b 1 (d (b 4 l l)) l) l))) (b 6 l l)) (b 13 (b 6 (b 3 (b 1 l (b 1 (d (b 4 l l)) l)) l) l) l))

theorem Exact136SmallJob440 : ((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 4).drop 2).take 1).step).drop 53).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_6_correct]
  exact leaf440

end LangtonsAnt.RankPorts.ChartWork
