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

private theorem leaf283 : ((((((cache_0_1_0_9_2).drop 39).take 19).drop 9).drop 5).drop 2).good := (b 1 (d (b 8 l l)) l)

theorem Exact136SmallJob283 : (((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).drop 9).drop 5).drop 2).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  exact leaf283

private theorem leaf284 : ((((cache_0_1_0_9_2).drop 39).drop 19).take 10).good := (b 5 l (b 2 l (b 1 l (b 1 l (d (b 5 l l))))))

theorem Exact136SmallJob284 : (((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).drop 19).take 10).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  exact leaf284

private theorem leaf285 : (((((cache_0_1_0_9_2).drop 39).drop 19).drop 10).take 5).good := (b 2 l (b 1 l (b 1 l (d (b 2 l (b 1 l (d (b 7 (b 3 l l) l))))))))

theorem Exact136SmallJob285 : ((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).drop 19).drop 10).take 5).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  exact leaf285

private theorem leaf286 : ((((((cache_0_1_0_9_2).drop 39).drop 19).drop 10).drop 5).take 2).good := l

theorem Exact136SmallJob286 : (((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).drop 19).drop 10).drop 5).take 2).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  exact leaf286

end LangtonsAnt.RankPorts.ChartWork
