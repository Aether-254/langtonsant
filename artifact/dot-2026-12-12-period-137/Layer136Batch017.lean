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

private theorem leaf212 : ((cache_0_1_0_9_0_194_12_31_0_2).drop 54).good := (b 27 (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))) (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))))

theorem Exact136SmallJob212 : ((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 16).drop 8).drop 4).drop 2).drop 1).step).take 1).step).drop 2).take 1).step).drop 54).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_12_correct]
  rw [cache_0_1_0_9_0_194_12_31_correct]
  rw [cache_0_1_0_9_0_194_12_31_0_correct]
  rw [cache_0_1_0_9_0_194_12_31_0_2_correct]
  exact leaf212

private theorem leaf213 : ((cache_0_1_0_9_0_194_12_31_0_3).take 52).good := (b 26 (b 13 (b 6 l (b 3 l l)) (b 6 l (b 3 l (b 2 (b 1 l (d (b 3 l l))) l)))) (b 13 (b 6 l l) (b 6 l l)))

theorem Exact136SmallJob213 : ((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 16).drop 8).drop 4).drop 2).drop 1).step).take 1).step).drop 2).drop 1).step).take 52).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_12_correct]
  rw [cache_0_1_0_9_0_194_12_31_correct]
  rw [cache_0_1_0_9_0_194_12_31_0_correct]
  rw [cache_0_1_0_9_0_194_12_31_0_3_correct]
  exact leaf213

end LangtonsAnt.RankPorts.ChartWork
