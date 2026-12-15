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

private theorem leaf671 : (((cache_2_1_0_9_0_71_11).drop 12).drop 6).good := (b 3 l (b 2 l l))

theorem Exact136SmallJob671 : (((((((((((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 7).drop 4).take 2).take 1).step).drop 12).drop 6).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  rw [cache_2_1_0_9_0_71_correct]
  rw [cache_2_1_0_9_0_71_11_correct]
  exact leaf671

private theorem leaf672 : ((cache_2_1_0_9_0_71_12).take 9).good := (b 4 (b 2 l (b 1 l (d (b 10 (b 5 l l) l)))) (b 2 l l))

theorem Exact136SmallJob672 : ((((((((((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 7).drop 4).take 2).drop 1).step).take 9).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  rw [cache_2_1_0_9_0_71_correct]
  rw [cache_2_1_0_9_0_71_12_correct]
  exact leaf672

private theorem leaf673 : (((cache_2_1_0_9_0_71_12).drop 9).take 4).good := (b 2 (b 1 (d (b 6 l l)) l) (b 1 (d (b 9 (b 4 l l) l)) l))

theorem Exact136SmallJob673 : (((((((((((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 7).drop 4).take 2).drop 1).step).drop 9).take 4).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  rw [cache_2_1_0_9_0_71_correct]
  rw [cache_2_1_0_9_0_71_12_correct]
  exact leaf673

private theorem leaf674 : ((((cache_2_1_0_9_0_71_12).drop 9).drop 4).take 2).good := l

theorem Exact136SmallJob674 : ((((((((((((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 7).drop 4).take 2).drop 1).step).drop 9).drop 4).take 2).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  rw [cache_2_1_0_9_0_71_correct]
  rw [cache_2_1_0_9_0_71_12_correct]
  exact leaf674

end LangtonsAnt.RankPorts.ChartWork
