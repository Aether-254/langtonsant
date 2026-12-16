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

private theorem leaf597 : ((cache_1_1_1_1_23_5_2_2).drop 42).good := (b 21 (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l))) (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l))))

theorem Exact136SmallJob597 : (((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).drop 2).take 1).step).drop 2).take 1).step).drop 42).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_2_correct]
  rw [cache_1_1_1_1_23_5_2_2_correct]
  exact leaf597

private theorem leaf598 : ((((cache_1_1_1_1_23_5_2_3).take 136).take 68).take 34).good := (b 17 (b 8 (b 4 l l) (b 4 l (b 2 l l))) (b 8 (b 4 l l) (b 4 l (b 2 l l))))

theorem Exact136SmallJob598 : (((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).drop 2).take 1).step).drop 2).drop 1).step).take 136).take 68).take 34).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_2_correct]
  rw [cache_1_1_1_1_23_5_2_3_correct]
  exact leaf598

end LangtonsAnt.RankPorts.ChartWork
