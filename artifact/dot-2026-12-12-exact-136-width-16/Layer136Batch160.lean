import CacheLayer136d7

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf683 : ((((cache_2_1_0_9_0_71_14).drop 4).drop 2).take 1).good := (d (b 35 (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 9 l (b 4 l l))) (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 9 l l))))

theorem Exact136SmallJob683 : ((((((((((((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 7).drop 4).drop 2).drop 1).step).drop 4).drop 2).take 1).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  rw [cache_2_1_0_9_0_71_correct]
  rw [cache_2_1_0_9_0_71_14_correct]
  exact leaf683

private theorem leaf684 : ((((cache_2_1_0_9_0_71_14).drop 4).drop 2).drop 1).good := (b 1 (d (b 5 l l)) (d (b 2 l (b 1 (d l) l))))

theorem Exact136SmallJob684 : ((((((((((((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 7).drop 4).drop 2).drop 1).step).drop 4).drop 2).drop 1).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  rw [cache_2_1_0_9_0_71_correct]
  rw [cache_2_1_0_9_0_71_14_correct]
  exact leaf684

end LangtonsAnt.RankPorts.ChartWork
