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

private theorem leaf592 : (((((cache_1_1_1_1_23_5_2_1).drop 218).drop 109).take 54).take 27).good := (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 3 l (b 2 l l))))

theorem Exact136SmallJob592 : ((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).drop 2).take 1).step).take 2).drop 1).step).drop 218).drop 109).take 54).take 27).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_2_correct]
  rw [cache_1_1_1_1_23_5_2_1_correct]
  exact leaf592

private theorem leaf593 : (((((cache_1_1_1_1_23_5_2_1).drop 218).drop 109).take 54).drop 27).good := (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l l) (b 3 l l)))

theorem Exact136SmallJob593 : ((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).drop 2).take 1).step).take 2).drop 1).step).drop 218).drop 109).take 54).drop 27).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_2_correct]
  rw [cache_1_1_1_1_23_5_2_1_correct]
  exact leaf593

private theorem leaf594 : (((((cache_1_1_1_1_23_5_2_1).drop 218).drop 109).drop 54).take 27).good := (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l)))

theorem Exact136SmallJob594 : ((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).drop 2).take 1).step).take 2).drop 1).step).drop 218).drop 109).drop 54).take 27).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_2_correct]
  rw [cache_1_1_1_1_23_5_2_1_correct]
  exact leaf594

end LangtonsAnt.RankPorts.ChartWork
