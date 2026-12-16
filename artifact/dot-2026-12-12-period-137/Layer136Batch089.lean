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

private theorem leaf300 : (((((cache_0_1_0_9_3).take 9).drop 4).take 2).take 1).good := l

theorem Exact136SmallJob300 : ((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 9).drop 4).take 2).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_3_correct]
  exact leaf300

private theorem leaf303 : (((((cache_0_1_0_9_3).take 9).drop 4).drop 2).take 1).good := (d (b 27 (b 13 (b 6 l (b 3 l l)) (b 7 l (b 3 l l))) (b 13 (b 6 l l) (b 7 (b 3 l l) l))))

theorem Exact136SmallJob303 : ((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 9).drop 4).drop 2).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_3_correct]
  exact leaf303

private theorem leaf312 : ((((((cache_0_1_0_9_3).take 9).drop 4).drop 2).drop 1).drop 1).good := l

theorem Exact136SmallJob312 : (((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 9).drop 4).drop 2).drop 1).drop 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_3_correct]
  exact leaf312

private theorem leaf313 : (((cache_0_1_0_9_3).drop 9).take 4).good := (b 2 l (b 1 (d l) l))

theorem Exact136SmallJob313 : ((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 9).take 4).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_3_correct]
  exact leaf313

end LangtonsAnt.RankPorts.ChartWork
