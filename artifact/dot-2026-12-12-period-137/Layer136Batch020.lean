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

private theorem leaf261 : (((cache_0_1_0_9_0_194_14_11_2_2).take 92).drop 46).good := (b 23 (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))))

theorem Exact136SmallJob261 : (((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).drop 1).step).drop 6).drop 3).drop 1).drop 1).step).drop 2).take 1).step).take 6).take 3).drop 1).drop 1).step).take 92).drop 46).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_14_correct]
  rw [cache_0_1_0_9_0_194_14_11_correct]
  rw [cache_0_1_0_9_0_194_14_11_2_correct]
  rw [cache_0_1_0_9_0_194_14_11_2_2_correct]
  exact leaf261

private theorem leaf262 : (((cache_0_1_0_9_0_194_14_11_2_2).drop 92).take 46).good := (b 23 (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))))

theorem Exact136SmallJob262 : (((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).drop 1).step).drop 6).drop 3).drop 1).drop 1).step).drop 2).take 1).step).take 6).take 3).drop 1).drop 1).step).drop 92).take 46).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_14_correct]
  rw [cache_0_1_0_9_0_194_14_11_correct]
  rw [cache_0_1_0_9_0_194_14_11_2_correct]
  rw [cache_0_1_0_9_0_194_14_11_2_2_correct]
  exact leaf262

end LangtonsAnt.RankPorts.ChartWork
