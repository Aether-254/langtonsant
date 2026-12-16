import CacheLayer136d10

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf214 : ((cache_0_1_0_9_0_194_12_31_0_3).drop 52).good := (b 26 (b 13 (b 6 l l) (b 6 l l)) (b 13 (b 6 l l) (b 7 l (b 3 (b 1 l l) l))))

theorem Exact136SmallJob214 : ((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 16).drop 8).drop 4).drop 2).drop 1).step).take 1).step).drop 2).drop 1).step).drop 52).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_12_correct]
  rw [cache_0_1_0_9_0_194_12_31_correct]
  rw [cache_0_1_0_9_0_194_12_31_0_correct]
  rw [cache_0_1_0_9_0_194_12_31_0_3_correct]
  exact leaf214

private theorem leaf258 : ((cache_0_1_0_9_0_194_14_11_2_1).take 42).good := (b 21 (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l))) (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l))))

theorem Exact136SmallJob258 : ((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).drop 1).step).drop 6).drop 3).drop 1).drop 1).step).drop 2).take 1).step).take 6).take 3).drop 1).take 1).step).take 42).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_14_correct]
  rw [cache_0_1_0_9_0_194_14_11_correct]
  rw [cache_0_1_0_9_0_194_14_11_2_correct]
  rw [cache_0_1_0_9_0_194_14_11_2_1_correct]
  exact leaf258

end LangtonsAnt.RankPorts.ChartWork
