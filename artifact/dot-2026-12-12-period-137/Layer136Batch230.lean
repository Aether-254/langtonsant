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

private theorem leaf244 : ((cache_0_1_0_9_0_194_13_11_1).drop 6).good := (b 3 l l)

theorem Exact136SmallJob244 : (((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).take 1).step).drop 6).drop 3).drop 1).drop 1).step).take 2).drop 1).step).drop 6).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_13_correct]
  rw [cache_0_1_0_9_0_194_13_11_correct]
  rw [cache_0_1_0_9_0_194_13_11_1_correct]
  exact leaf244

private theorem leaf249 : ((cache_0_1_0_9_0_194_14_8_0).take 36).good := (b 18 (b 9 (b 4 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 9 (b 4 l (b 2 l l)) (b 4 l (b 2 l l))))

theorem Exact136SmallJob249 : (((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).drop 1).step).drop 6).take 3).drop 1).drop 1).step).take 2).take 1).step).take 36).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_14_correct]
  rw [cache_0_1_0_9_0_194_14_8_correct]
  rw [cache_0_1_0_9_0_194_14_8_0_correct]
  exact leaf249

private theorem leaf250 : ((cache_0_1_0_9_0_194_14_8_0).drop 36).good := (b 18 (b 9 (b 4 l (b 2 l l)) (b 4 l (b 2 l l))) (b 9 (b 4 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))

theorem Exact136SmallJob250 : (((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).drop 1).step).drop 6).take 3).drop 1).drop 1).step).take 2).take 1).step).drop 36).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_14_correct]
  rw [cache_0_1_0_9_0_194_14_8_correct]
  rw [cache_0_1_0_9_0_194_14_8_0_correct]
  exact leaf250

private theorem leaf257 : ((((cache_0_1_0_9_0_194_14_11_2).take 6).take 3).take 1).good := l

theorem Exact136SmallJob257 : (((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).drop 1).step).drop 6).drop 3).drop 1).drop 1).step).drop 2).take 1).step).take 6).take 3).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_14_correct]
  rw [cache_0_1_0_9_0_194_14_11_correct]
  rw [cache_0_1_0_9_0_194_14_11_2_correct]
  exact leaf257

end LangtonsAnt.RankPorts.ChartWork
