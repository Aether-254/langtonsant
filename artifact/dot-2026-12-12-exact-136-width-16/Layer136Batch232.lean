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

private theorem leaf430 : ((cache_1_1_1_1_11_9_2_158_38).take 1).good := (d (b 9 (b 4 l (b 2 l l)) (b 4 l l)))

theorem Exact136SmallJob430 : ((((((((((((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).drop 88).drop 44).drop 22).take 11).take 5).drop 2).drop 1).drop 1).step).drop 24).drop 12).take 6).take 3).drop 1).drop 1).step).take 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_2_correct]
  rw [cache_1_1_1_1_11_9_2_158_correct]
  rw [cache_1_1_1_1_11_9_2_158_38_correct]
  exact leaf430

private theorem leaf669 : (((cache_2_1_0_9_0_71_11_17_23).take 2).drop 1).good := l

theorem Exact136SmallJob669 : (((((((((((((((((((((((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 7).drop 4).take 2).take 1).step).drop 12).take 6).drop 3).drop 1).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).take 2).drop 1).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  rw [cache_2_1_0_9_0_71_correct]
  rw [cache_2_1_0_9_0_71_11_correct]
  rw [cache_2_1_0_9_0_71_11_17_correct]
  rw [cache_2_1_0_9_0_71_11_17_23_correct]
  exact leaf669

private theorem leaf670 : ((cache_2_1_0_9_0_71_11_17_23).drop 2).good := l

theorem Exact136SmallJob670 : ((((((((((((((((((((((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 7).drop 4).take 2).take 1).step).drop 12).take 6).drop 3).drop 1).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 2).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  rw [cache_2_1_0_9_0_71_correct]
  rw [cache_2_1_0_9_0_71_11_correct]
  rw [cache_2_1_0_9_0_71_11_17_correct]
  rw [cache_2_1_0_9_0_71_11_17_23_correct]
  exact leaf670

end LangtonsAnt.RankPorts.ChartWork
