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

private theorem leaf096 : ((cache_0_1_0_9_0_119_1).take 3).good := (b 1 l (b 1 (d (b 28 (b 14 l (b 7 l (b 3 (b 1 l l) (b 2 (b 1 (d (b 3 l l)) l) l)))) (b 14 (b 7 l l) l))) (d (b 20 (b 10 l (b 5 l l)) (b 10 l l)))))

theorem Exact136SmallJob096 : ((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).take 55).take 27).take 13).drop 6).drop 3).take 2).drop 1).step).drop 1).step).take 3).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_119_correct]
  rw [cache_0_1_0_9_0_119_1_correct]
  exact leaf096

private theorem leaf097 : ((cache_0_1_0_9_0_119_1).drop 3).good := (b 1 l (b 1 (d (b 2 l l)) l))

theorem Exact136SmallJob097 : ((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).take 55).take 27).take 13).drop 6).drop 3).take 2).drop 1).step).drop 1).step).drop 3).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_119_correct]
  rw [cache_0_1_0_9_0_119_1_correct]
  exact leaf097

private theorem leaf104 : ((cache_0_1_0_9_0_178_1).take 6).good := l

theorem Exact136SmallJob104 : (((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).take 27).drop 13).take 7).take 3).drop 1).take 1).step).take 2).drop 1).step).take 6).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_178_correct]
  rw [cache_0_1_0_9_0_178_1_correct]
  exact leaf104

private theorem leaf105 : (((cache_0_1_0_9_0_178_1).drop 6).take 3).good := (b 1 l (b 1 l l))

theorem Exact136SmallJob105 : ((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).take 27).drop 13).take 7).take 3).drop 1).take 1).step).take 2).drop 1).step).drop 6).take 3).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_178_correct]
  rw [cache_0_1_0_9_0_178_1_correct]
  exact leaf105

end LangtonsAnt.RankPorts.ChartWork
