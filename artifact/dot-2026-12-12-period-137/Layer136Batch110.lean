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

private theorem leaf391 : ((cache_1_1_1_1_11_2).drop 6).good := (b 3 (b 1 (d (b 15 (b 7 l l) (b 7 l l))) (b 1 (d (b 6 l l)) l)) (b 1 l (b 1 (d (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l)))) l)))

theorem Exact136SmallJob391 : (((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).take 5).drop 2).take 1).step).drop 6).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_2_correct]
  exact leaf391

private theorem leaf395 : (((cache_1_1_1_1_11_8).take 6).take 3).good := (b 1 (d (b 13 (b 6 l l) (b 7 l l))) l)

theorem Exact136SmallJob395 : (((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).take 1).step).take 6).take 3).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_8_correct]
  exact leaf395

end LangtonsAnt.RankPorts.ChartWork
