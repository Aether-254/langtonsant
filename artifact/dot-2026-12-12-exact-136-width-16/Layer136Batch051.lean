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

private theorem leaf648 : (((((cache_2_1_0).drop 5).drop 2).drop 1).take 1).good := (d (b 12 (b 6 l l) (b 6 (b 3 (b 1 l (b 1 l (d (b 5 l l)))) (b 1 l (b 1 (d (b 4 l l)) l))) (b 3 (b 1 l (b 1 l (d (b 5 l (b 2 l (b 1 l (b 1 (d (b 8 l l)) l))))))) (b 1 l (b 1 (d (b 4 l l)) l))))))

theorem Exact136SmallJob648 : ((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).take 1).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  exact leaf648

private theorem leaf697 : ((cache_2_1_1).take 1).good := (d (b 12 (b 6 l l) (b 6 l l)))

theorem Exact136SmallJob697 : (((((((p136_2).drop 1).step).take 2).drop 1).step).take 1).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_1_correct]
  exact leaf697

private theorem leaf698 : ((cache_2_1_1).drop 1).good := (d (b 12 (b 6 (b 3 l (b 1 l (b 1 l (d (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l))))))) (b 3 (b 1 (d (b 9 (b 4 l l) l)) l) l)) l))

theorem Exact136SmallJob698 : (((((((p136_2).drop 1).step).take 2).drop 1).step).drop 1).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_1_correct]
  exact leaf698

end LangtonsAnt.RankPorts.ChartWork
