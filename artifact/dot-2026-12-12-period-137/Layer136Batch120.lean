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

private theorem leaf198 : ((cache_0_1_0_9_0_194_12).take 16).good := (b 8 l (b 4 (b 2 l (b 1 l (d (b 7 (b 3 l l) (b 4 l l))))) (b 2 (b 1 (d (b 11 (b 5 l l) (b 5 l l))) l) (b 1 l (d (b 10 (b 5 l l) l))))))

theorem Exact136SmallJob198 : (((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).take 16).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_12_correct]
  exact leaf198

private theorem leaf199 : (((cache_0_1_0_9_0_194_12).drop 16).take 8).good := (b 4 (b 2 l l) (b 2 (b 1 l (d (b 25 (b 12 (b 6 l (b 3 l l)) (b 6 l (b 3 l l))) (b 13 (b 6 l (b 3 l l)) (b 6 l (b 3 l l)))))) (b 1 l (d (b 6 l l)))))

theorem Exact136SmallJob199 : ((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 16).take 8).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_12_correct]
  exact leaf199

end LangtonsAnt.RankPorts.ChartWork
