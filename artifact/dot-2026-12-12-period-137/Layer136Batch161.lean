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

private theorem leaf107 : ((cache_0_1_0_9_0_178_1_10).take 7).good := (b 3 l l)

theorem Exact136SmallJob107 : ((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).take 27).drop 13).take 7).take 3).drop 1).take 1).step).take 2).drop 1).step).drop 6).drop 3).drop 1).take 1).step).take 7).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_178_correct]
  rw [cache_0_1_0_9_0_178_1_correct]
  rw [cache_0_1_0_9_0_178_1_10_correct]
  exact leaf107

private theorem leaf108 : (((cache_0_1_0_9_0_178_1_10).drop 7).take 3).good := l

theorem Exact136SmallJob108 : (((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).take 27).drop 13).take 7).take 3).drop 1).take 1).step).take 2).drop 1).step).drop 6).drop 3).drop 1).take 1).step).drop 7).take 3).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_178_correct]
  rw [cache_0_1_0_9_0_178_1_correct]
  rw [cache_0_1_0_9_0_178_1_10_correct]
  exact leaf108

private theorem leaf109 : ((((cache_0_1_0_9_0_178_1_10).drop 7).drop 3).take 2).good := l

theorem Exact136SmallJob109 : ((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).take 27).drop 13).take 7).take 3).drop 1).take 1).step).take 2).drop 1).step).drop 6).drop 3).drop 1).take 1).step).drop 7).drop 3).take 2).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_178_correct]
  rw [cache_0_1_0_9_0_178_1_correct]
  rw [cache_0_1_0_9_0_178_1_10_correct]
  exact leaf109

private theorem leaf110 : (((((cache_0_1_0_9_0_178_1_10).drop 7).drop 3).drop 2).take 1).good := (d (b 2 (b 1 (d (b 25 (b 12 (b 6 l l) (b 6 l l)) (b 12 (b 6 l l) (b 6 l l)))) (d l)) (b 1 l (d l))))

theorem Exact136SmallJob110 : (((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).take 27).drop 13).take 7).take 3).drop 1).take 1).step).take 2).drop 1).step).drop 6).drop 3).drop 1).take 1).step).drop 7).drop 3).drop 2).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_178_correct]
  rw [cache_0_1_0_9_0_178_1_correct]
  rw [cache_0_1_0_9_0_178_1_10_correct]
  exact leaf110

end LangtonsAnt.RankPorts.ChartWork
