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

private theorem leaf345 : (((((cache_1_0_7).drop 14).drop 7).drop 3).drop 2).good := (b 1 (d (b 4 (b 2 l (b 1 (d (b 4 l l)) l)) (b 2 l (b 1 (d (b 14 (b 7 l l) (b 7 l (b 4 l (b 2 l l))))) (d (b 5 l (b 3 l (b 1 l (b 1 l (d (b 6 l l))))))))))) (d (b 3 l l)))

theorem Exact136SmallJob345 : ((((((((((((p136_1).take 1).step).take 8).drop 4).drop 2).drop 1).step).drop 14).drop 7).drop 3).drop 2).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_7_correct]
  exact leaf345

private theorem leaf348 : (((cache_1_0_11).take 14).take 7).good := (b 3 (b 1 l (b 1 (d (b 4 l l)) (d (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l)))))) (b 2 (b 1 (d (b 3 l l)) l) (b 1 (d (b 6 (b 3 l l) l)) l)))

theorem Exact136SmallJob348 : ((((((((((p136_1).take 1).step).drop 8).take 4).drop 2).drop 1).step).take 14).take 7).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_11_correct]
  exact leaf348

end LangtonsAnt.RankPorts.ChartWork
