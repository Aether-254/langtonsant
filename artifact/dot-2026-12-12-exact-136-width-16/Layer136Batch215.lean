import CacheLayer136d8

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf619 : (((cache_1_1_1_1_23_5_3_2).drop 76).drop 38).good := (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 9 (b 4 l l) (b 5 l l)))

theorem Exact136SmallJob619 : ((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).drop 2).drop 1).step).drop 2).take 1).step).drop 76).drop 38).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_3_correct]
  rw [cache_1_1_1_1_23_5_3_2_correct]
  exact leaf619

private theorem leaf662 : ((cache_2_1_0_9_0_71_11_17).take 12).good := (b 6 l l)

theorem Exact136SmallJob662 : ((((((((((((((((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 7).drop 4).take 2).take 1).step).drop 12).take 6).drop 3).drop 1).drop 1).step).take 12).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  rw [cache_2_1_0_9_0_71_correct]
  rw [cache_2_1_0_9_0_71_11_correct]
  rw [cache_2_1_0_9_0_71_11_17_correct]
  exact leaf662

private theorem leaf663 : (((cache_2_1_0_9_0_71_11_17).drop 12).take 6).good := (b 3 l (b 1 l (b 1 l l)))

theorem Exact136SmallJob663 : (((((((((((((((((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 7).drop 4).take 2).take 1).step).drop 12).take 6).drop 3).drop 1).drop 1).step).drop 12).take 6).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  rw [cache_2_1_0_9_0_71_correct]
  rw [cache_2_1_0_9_0_71_11_correct]
  rw [cache_2_1_0_9_0_71_11_17_correct]
  exact leaf663

private theorem leaf664 : ((((cache_2_1_0_9_0_71_11_17).drop 12).drop 6).take 3).good := l

theorem Exact136SmallJob664 : ((((((((((((((((((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 7).drop 4).take 2).take 1).step).drop 12).take 6).drop 3).drop 1).drop 1).step).drop 12).drop 6).take 3).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  rw [cache_2_1_0_9_0_71_correct]
  rw [cache_2_1_0_9_0_71_11_correct]
  rw [cache_2_1_0_9_0_71_11_17_correct]
  exact leaf664

end LangtonsAnt.RankPorts.ChartWork
