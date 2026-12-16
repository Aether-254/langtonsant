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

private theorem leaf476 : (((((cache_1_1_1_1_23_4_2).drop 162).drop 81).take 40).drop 20).good := (b 10 (b 5 l l) (b 5 l l))

theorem Exact136SmallJob476 : ((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).drop 2).take 1).step).drop 162).drop 81).take 40).drop 20).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_4_correct]
  rw [cache_1_1_1_1_23_4_2_correct]
  exact leaf476

private theorem leaf477 : ((((cache_1_1_1_1_23_4_2).drop 162).drop 81).drop 40).good := (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 (b 2 l l) l) (b 5 l (b 3 (b 1 (d l) (b 1 (d (b 6 (b 3 l l) (b 3 l l))) l)) l))))

theorem Exact136SmallJob477 : (((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).drop 2).take 1).step).drop 162).drop 81).drop 40).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_4_correct]
  rw [cache_1_1_1_1_23_4_2_correct]
  exact leaf477

end LangtonsAnt.RankPorts.ChartWork
