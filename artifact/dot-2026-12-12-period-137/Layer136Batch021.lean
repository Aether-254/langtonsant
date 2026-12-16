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

private theorem leaf263 : (((cache_0_1_0_9_0_194_14_11_2_2).drop 92).drop 46).good := (b 23 (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))))

theorem Exact136SmallJob263 : (((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).drop 1).step).drop 6).drop 3).drop 1).drop 1).step).drop 2).take 1).step).take 6).take 3).drop 1).drop 1).step).drop 92).drop 46).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_14_correct]
  rw [cache_0_1_0_9_0_194_14_11_correct]
  rw [cache_0_1_0_9_0_194_14_11_2_correct]
  rw [cache_0_1_0_9_0_194_14_11_2_2_correct]
  exact leaf263

private theorem leaf431 : ((cache_1_1_1_1_11_9_2_158_38_1).take 36).good := (b 18 (b 9 (b 4 l (b 2 l l)) (b 4 l (b 2 l l))) (b 9 (b 4 l (b 2 l l)) (b 4 l (b 2 l l))))

theorem Exact136SmallJob431 : ((((((((((((((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).drop 88).drop 44).drop 22).take 11).take 5).drop 2).drop 1).drop 1).step).drop 24).drop 12).take 6).take 3).drop 1).drop 1).step).drop 1).step).take 36).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_2_correct]
  rw [cache_1_1_1_1_11_9_2_158_correct]
  rw [cache_1_1_1_1_11_9_2_158_38_correct]
  rw [cache_1_1_1_1_11_9_2_158_38_1_correct]
  exact leaf431

end LangtonsAnt.RankPorts.ChartWork
