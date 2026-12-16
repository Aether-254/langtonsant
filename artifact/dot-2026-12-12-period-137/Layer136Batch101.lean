import CacheLayer136d6

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf095 : ((cache_0_1_0_9_0_119).take 1).good := l

theorem Exact136SmallJob095 : ((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).take 55).take 27).take 13).drop 6).drop 3).take 2).drop 1).step).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_119_correct]
  exact leaf095

private theorem leaf103 : (((cache_0_1_0_9_0_178).take 2).take 1).good := (d (b 12 (b 6 l l) (b 6 l (b 3 l (b 1 l l)))))

theorem Exact136SmallJob103 : (((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).take 27).drop 13).take 7).take 3).drop 1).take 1).step).take 2).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_178_correct]
  exact leaf103

private theorem leaf113 : ((cache_0_1_0_9_0_178).drop 2).good := (b 1 l (d (b 10 (b 5 (b 2 l l) (b 2 l (b 1 l (b 1 l (d (b 6 l (b 3 l (b 1 l l)))))))) (b 5 l (b 2 l (b 1 l l))))))

theorem Exact136SmallJob113 : ((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).take 27).drop 13).take 7).take 3).drop 1).take 1).step).drop 2).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_178_correct]
  exact leaf113

private theorem leaf118 : ((cache_0_1_0_9_0_194).take 7).good := l

theorem Exact136SmallJob118 : ((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).take 7).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  exact leaf118

end LangtonsAnt.RankPorts.ChartWork
