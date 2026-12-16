import CacheLayer136d9

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf223 : ((cache_0_1_0_9_0_194_13_6_41).drop 1).good := (d (b 25 (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))))

theorem Exact136SmallJob223 : ((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).take 1).step).drop 6).take 3).take 1).step).drop 21).drop 11).drop 5).drop 3).drop 1).take 1).step).drop 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_13_correct]
  rw [cache_0_1_0_9_0_194_13_6_correct]
  rw [cache_0_1_0_9_0_194_13_6_41_correct]
  exact leaf223

private theorem leaf225 : (((cache_0_1_0_9_0_194_13_7_0).take 64).take 32).good := (b 16 (b 8 (b 4 l (b 2 l l)) (b 4 l l)) (b 8 (b 4 l l) (b 4 l (b 2 l l))))

theorem Exact136SmallJob225 : ((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).take 1).step).drop 6).take 3).drop 1).take 1).step).take 2).take 1).step).take 64).take 32).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_13_correct]
  rw [cache_0_1_0_9_0_194_13_7_correct]
  rw [cache_0_1_0_9_0_194_13_7_0_correct]
  exact leaf225

end LangtonsAnt.RankPorts.ChartWork
