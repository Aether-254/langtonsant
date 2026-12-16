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

private theorem leaf462 : ((((cache_1_1_1_1_23_4_2).take 162).take 81).drop 40).good := (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 (b 2 l (b 1 l (b 1 (d (b 2 l l)) l))) l)))

theorem Exact136SmallJob462 : (((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).drop 2).take 1).step).take 162).take 81).drop 40).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_4_correct]
  rw [cache_1_1_1_1_23_4_2_correct]
  exact leaf462

private theorem leaf463 : ((((cache_1_1_1_1_23_4_2).take 162).drop 81).take 40).good := (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l)))

theorem Exact136SmallJob463 : (((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).drop 2).take 1).step).take 162).drop 81).take 40).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_4_correct]
  rw [cache_1_1_1_1_23_4_2_correct]
  exact leaf463

end LangtonsAnt.RankPorts.ChartWork
