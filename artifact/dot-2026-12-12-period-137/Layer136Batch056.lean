import CacheLayer136d4

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf056 : ((((cache_0_0_10_9).drop 6).drop 3).drop 1).good := (b 1 l (d (b 24 (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 l l)) (b 12 (b 6 l l) (b 6 l l)))))

theorem Exact136SmallJob056 : ((((((((((((((((p136_0).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 6).drop 3).drop 1).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_10_correct]
  rw [cache_0_0_10_9_correct]
  exact leaf056

private theorem leaf060 : ((cache_0_1_0_1).take 72).good := (b 36 (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l))) (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) l)))

theorem Exact136SmallJob060 : (((((((((((p136_0).drop 1).step).take 2).take 1).step).take 5).take 2).drop 1).step).take 72).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_1_correct]
  exact leaf060

end LangtonsAnt.RankPorts.ChartWork
