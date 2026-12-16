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

private theorem leaf131 : ((cache_0_1_0_9_0_194_11_57_15_3).take 36).good := (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l)))

theorem Exact136SmallJob131 : ((((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).take 4).drop 2).drop 1).step).drop 8).drop 4).drop 2).drop 1).step).drop 3).take 1).step).take 36).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_57_correct]
  rw [cache_0_1_0_9_0_194_11_57_15_correct]
  rw [cache_0_1_0_9_0_194_11_57_15_3_correct]
  exact leaf131

private theorem leaf132 : ((cache_0_1_0_9_0_194_11_57_15_3).drop 36).good := (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l)))

theorem Exact136SmallJob132 : ((((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).take 4).drop 2).drop 1).step).drop 8).drop 4).drop 2).drop 1).step).drop 3).take 1).step).drop 36).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_57_correct]
  rw [cache_0_1_0_9_0_194_11_57_15_correct]
  rw [cache_0_1_0_9_0_194_11_57_15_3_correct]
  exact leaf132

private theorem leaf148 : ((cache_0_1_0_9_0_194_11_62_17_0).take 42).good := (b 21 (b 10 (b 5 l l) (b 5 l (b 3 l l))) (b 10 (b 5 l (b 2 l l)) (b 5 l (b 3 l l))))

theorem Exact136SmallJob148 : (((((((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 12).take 6).drop 3).drop 1).drop 1).step).take 5).take 2).take 1).step).take 42).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_62_correct]
  rw [cache_0_1_0_9_0_194_11_62_17_correct]
  rw [cache_0_1_0_9_0_194_11_62_17_0_correct]
  exact leaf148

end LangtonsAnt.RankPorts.ChartWork
