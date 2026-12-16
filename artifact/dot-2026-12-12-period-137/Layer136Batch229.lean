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

private theorem leaf237 : ((cache_0_1_0_9_0_194_13_10_2).drop 37).good := (b 19 (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))))

theorem Exact136SmallJob237 : ((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).take 1).step).drop 6).drop 3).drop 1).take 1).step).take 13).take 6).take 3).drop 1).drop 1).step).drop 37).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_13_correct]
  rw [cache_0_1_0_9_0_194_13_10_correct]
  rw [cache_0_1_0_9_0_194_13_10_2_correct]
  exact leaf237

private theorem leaf242 : (((cache_0_1_0_9_0_194_13_11_1).take 6).take 3).good := (b 1 l (b 1 (d (b 6 (b 3 l l) (b 3 l l))) l))

theorem Exact136SmallJob242 : ((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).take 1).step).drop 6).drop 3).drop 1).drop 1).step).take 2).drop 1).step).take 6).take 3).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_13_correct]
  rw [cache_0_1_0_9_0_194_13_11_correct]
  rw [cache_0_1_0_9_0_194_13_11_1_correct]
  exact leaf242

private theorem leaf243 : (((cache_0_1_0_9_0_194_13_11_1).take 6).drop 3).good := (b 1 (d (b 8 (b 4 l l) (b 4 l l))) (b 1 (d (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))) l))

theorem Exact136SmallJob243 : ((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).take 1).step).drop 6).drop 3).drop 1).drop 1).step).take 2).drop 1).step).take 6).drop 3).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_13_correct]
  rw [cache_0_1_0_9_0_194_13_11_correct]
  rw [cache_0_1_0_9_0_194_13_11_1_correct]
  exact leaf243

end LangtonsAnt.RankPorts.ChartWork
