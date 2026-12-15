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

private theorem leaf690 : (((((cache_2_1_0_9_2).drop 29).drop 14).drop 7).take 4).good := l

theorem Exact136SmallJob690 : ((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 29).drop 14).drop 7).take 4).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_2_correct]
  exact leaf690

private theorem leaf691 : ((((((cache_2_1_0_9_2).drop 29).drop 14).drop 7).drop 4).take 2).good := l

theorem Exact136SmallJob691 : (((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 29).drop 14).drop 7).drop 4).take 2).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_2_correct]
  exact leaf691

private theorem leaf692 : (((((((cache_2_1_0_9_2).drop 29).drop 14).drop 7).drop 4).drop 2).take 1).good := l

theorem Exact136SmallJob692 : ((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 29).drop 14).drop 7).drop 4).drop 2).take 1).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_2_correct]
  exact leaf692

private theorem leaf695 : ((cache_2_1_0_9_3).take 8).good := (b 4 (b 2 l (b 1 l (d (b 7 l (b 4 l l))))) (b 2 l (b 1 l (d (b 9 l (b 5 l l))))))

theorem Exact136SmallJob695 : (((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 8).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_3_correct]
  exact leaf695

end LangtonsAnt.RankPorts.ChartWork
