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

private theorem leaf106 : ((((cache_0_1_0_9_0_178_1).drop 6).drop 3).take 1).good := l

theorem Exact136SmallJob106 : (((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).take 27).drop 13).take 7).take 3).drop 1).take 1).step).take 2).drop 1).step).drop 6).drop 3).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_178_correct]
  rw [cache_0_1_0_9_0_178_1_correct]
  exact leaf106

private theorem leaf112 : (((((cache_0_1_0_9_0_178_1).drop 6).drop 3).drop 1).drop 1).good := l

theorem Exact136SmallJob112 : ((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).take 27).drop 13).take 7).take 3).drop 1).take 1).step).take 2).drop 1).step).drop 6).drop 3).drop 1).drop 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_178_correct]
  rw [cache_0_1_0_9_0_178_1_correct]
  exact leaf112

private theorem leaf120 : (((cache_0_1_0_9_0_194_11).take 36).take 18).good := (b 9 (b 4 l (b 2 l (b 1 l l))) (b 4 l (b 2 l (b 1 l (b 1 (d (b 12 (b 6 l l) (b 6 l l))) l)))))

theorem Exact136SmallJob120 : ((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).take 36).take 18).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  exact leaf120

private theorem leaf121 : ((((cache_0_1_0_9_0_194_11).take 36).drop 18).take 9).good := (b 4 (b 2 (b 1 (d (b 10 (b 5 l l) (b 5 l l))) l) (b 1 (d (b 5 l (b 3 l l))) l)) l)

theorem Exact136SmallJob121 : (((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).take 36).drop 18).take 9).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  exact leaf121

end LangtonsAnt.RankPorts.ChartWork
