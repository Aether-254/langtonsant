import CacheLayer136d8

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf617 : (((cache_1_1_1_1_23_5_3_2).take 76).drop 38).good := (b 19 (b 9 (b 4 l (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))) (b 9 (b 4 l (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))))

theorem Exact136SmallJob617 : ((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).drop 2).drop 1).step).drop 2).take 1).step).take 76).drop 38).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_3_correct]
  rw [cache_1_1_1_1_23_5_3_2_correct]
  exact leaf617

private theorem leaf618 : (((cache_1_1_1_1_23_5_3_2).drop 76).take 38).good := (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 9 (b 4 l l) (b 5 (b 2 l l) (b 2 l l))))

theorem Exact136SmallJob618 : ((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).drop 2).drop 1).step).drop 2).take 1).step).drop 76).take 38).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_3_correct]
  rw [cache_1_1_1_1_23_5_3_2_correct]
  exact leaf618

end LangtonsAnt.RankPorts.ChartWork
