import CacheLayer136d5

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf449 : (((cache_1_1_1_1_23).drop 3).take 1).good := l

theorem Exact136SmallJob449 : ((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).take 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  exact leaf449

private theorem leaf649 : (((cache_2_1_0_9_0).take 48).take 24).good := (b 12 (b 6 l l) (b 6 l l))

theorem Exact136SmallJob649 : ((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 48).take 24).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  exact leaf649

private theorem leaf650 : (((cache_2_1_0_9_0).take 48).drop 24).good := (b 12 (b 6 (b 3 (b 1 l l) l) (b 3 (b 1 l (b 1 (d (b 1 l (d (b 1 (d (b 20 (b 10 l l) (b 10 l l))) (b 1 l (d (b 4 l (b 2 (b 1 l (d (d l))) l)))))))) l)) l)) (b 6 l l))

theorem Exact136SmallJob650 : ((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 48).drop 24).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  exact leaf650

private theorem leaf651 : ((((cache_2_1_0_9_0).drop 48).take 24).take 12).good := (b 6 l (b 3 l l))

theorem Exact136SmallJob651 : (((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).take 12).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  exact leaf651

end LangtonsAnt.RankPorts.ChartWork
