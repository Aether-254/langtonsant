import CacheLayer136d3

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf334 : (((cache_1_0_3).drop 84).take 42).good := (b 21 (b 10 (b 5 l l) (b 5 (b 2 l (b 1 l (b 1 (d (b 3 l l)) l))) (b 3 (b 1 l (b 1 l (d (b 3 l l)))) l))) (b 10 (b 5 l l) (b 5 (b 2 (b 1 l l) (b 1 l l)) (b 3 l l))))

theorem Exact136SmallJob334 : ((((((((((p136_1).take 1).step).take 8).take 4).drop 2).drop 1).step).drop 84).take 42).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_3_correct]
  exact leaf334

private theorem leaf335 : ((((cache_1_0_3).drop 84).drop 42).take 21).good := (b 10 (b 5 (b 2 (b 1 l l) (b 1 l (b 1 l l))) (b 2 l l)) (b 5 (b 2 l (b 1 l (b 1 l l))) (b 3 (b 1 l l) l)))

theorem Exact136SmallJob335 : (((((((((((p136_1).take 1).step).take 8).take 4).drop 2).drop 1).step).drop 84).drop 42).take 21).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_3_correct]
  exact leaf335

end LangtonsAnt.RankPorts.ChartWork
