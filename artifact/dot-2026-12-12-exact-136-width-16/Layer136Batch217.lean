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

private theorem leaf678 : (((cache_2_1_0_9_0_71_12_16).drop 2).drop 1).good := (d (b 2 (b 1 (d (b 35 (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l))) (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l))))) l) l))

theorem Exact136SmallJob678 : (((((((((((((((((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 7).drop 4).take 2).drop 1).step).drop 9).drop 4).drop 2).drop 1).take 1).step).drop 2).drop 1).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  rw [cache_2_1_0_9_0_71_correct]
  rw [cache_2_1_0_9_0_71_12_correct]
  rw [cache_2_1_0_9_0_71_12_16_correct]
  exact leaf678

end LangtonsAnt.RankPorts.ChartWork
