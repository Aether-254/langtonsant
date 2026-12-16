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

private theorem leaf485 : (((((((cache_1_1_1_1_23_5_0).take 93).take 46).drop 23).take 11).take 5).drop 2).good := (b 1 l (b 1 (d (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 5 (b 2 l l) (b 3 l l)))) l))

theorem Exact136SmallJob485 : (((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).take 1).step).take 93).take 46).drop 23).take 11).take 5).drop 2).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_0_correct]
  exact leaf485

end LangtonsAnt.RankPorts.ChartWork
