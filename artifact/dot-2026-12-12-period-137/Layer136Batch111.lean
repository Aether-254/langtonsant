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

private theorem leaf396 : (((cache_1_1_1_1_11_8).take 6).drop 3).good := (b 1 (d (b 33 (b 16 (b 8 l (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))) (b 17 (b 8 l (b 4 l l)) (b 8 l l)))) (b 1 (d (b 4 l (b 2 l l))) l))

theorem Exact136SmallJob396 : (((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).take 1).step).take 6).drop 3).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_8_correct]
  exact leaf396

private theorem leaf397 : ((cache_1_1_1_1_11_8).drop 6).good := (b 3 l (b 1 (d (b 13 (b 6 l l) (b 6 l l))) l))

theorem Exact136SmallJob397 : ((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).take 1).step).drop 6).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_8_correct]
  exact leaf397

private theorem leaf437 : ((((cache_1_1_1_1_11_9).take 4).drop 2).drop 1).good := (d (b 12 (b 6 l l) (b 6 l l)))

theorem Exact136SmallJob437 : ((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).drop 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  exact leaf437

end LangtonsAnt.RankPorts.ChartWork
