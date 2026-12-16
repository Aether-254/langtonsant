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

private theorem leaf228 : (((cache_0_1_0_9_0_194_13_7_0).drop 64).drop 32).good := (b 16 (b 8 (b 4 (b 2 l l) l) (b 4 (b 2 l l) l)) (b 8 (b 4 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))

theorem Exact136SmallJob228 : ((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).take 1).step).drop 6).take 3).drop 1).take 1).step).take 2).take 1).step).drop 64).drop 32).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_13_correct]
  rw [cache_0_1_0_9_0_194_13_7_correct]
  rw [cache_0_1_0_9_0_194_13_7_0_correct]
  exact leaf228

private theorem leaf234 : ((cache_0_1_0_9_0_194_13_10_1).take 30).good := (b 15 (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))

theorem Exact136SmallJob234 : ((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).take 1).step).drop 6).drop 3).drop 1).take 1).step).take 13).take 6).take 3).drop 1).take 1).step).take 30).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_13_correct]
  rw [cache_0_1_0_9_0_194_13_10_correct]
  rw [cache_0_1_0_9_0_194_13_10_1_correct]
  exact leaf234

end LangtonsAnt.RankPorts.ChartWork
