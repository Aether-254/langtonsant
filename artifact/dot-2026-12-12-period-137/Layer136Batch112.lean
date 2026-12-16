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

private theorem leaf438 : (((cache_1_1_1_1_11_9).drop 4).take 2).good := (b 1 (d (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) l))) (d (b 2 l l)))

theorem Exact136SmallJob438 : (((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 4).take 2).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  exact leaf438

private theorem leaf441 : ((((cache_1_1_1_1_11_9).drop 4).drop 2).drop 1).good := (d (b 6 l l))

theorem Exact136SmallJob441 : ((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 4).drop 2).drop 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  exact leaf441

private theorem leaf460 : ((((cache_1_1_1_1_23_4).take 4).take 2).drop 1).good := (d (b 13 (b 6 (b 3 (b 1 (d (b 7 (b 3 l l) (b 4 l l))) l) (b 1 l (b 1 (d (b 3 l l)) l))) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))))

theorem Exact136SmallJob460 : (((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).drop 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_4_correct]
  exact leaf460

end LangtonsAnt.RankPorts.ChartWork
