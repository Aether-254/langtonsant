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

private theorem leaf694 : ((cache_2_1_0_9_2_57).drop 2).good := (b 1 (d (b 7 l (b 4 l l))) (d (b 15 (b 7 (b 3 l l) l) (b 7 (b 3 l (b 2 l (b 1 l (d (b 7 (b 3 l l) (b 3 l l)))))) l))))

theorem Exact136SmallJob694 : ((((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 29).drop 14).drop 7).drop 4).drop 2).drop 1).step).drop 2).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_2_correct]
  rw [cache_2_1_0_9_2_57_correct]
  exact leaf694

end LangtonsAnt.RankPorts.ChartWork
