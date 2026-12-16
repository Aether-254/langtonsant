import CacheLayer136d4

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf074 : (((cache_0_1_0_4).drop 2).take 1).good := (d (b 35 (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l))) (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l)))))

theorem Exact136SmallJob074 : (((((((((((((p136_0).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).drop 2).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_4_correct]
  exact leaf074

private theorem leaf078 : ((cache_0_1_0_6).take 24).good := (b 12 (b 6 (b 3 l l) l) (b 6 (b 3 (b 1 l l) l) (b 3 (b 1 l (b 1 l l)) (b 1 l (b 1 l l)))))

theorem Exact136SmallJob078 : (((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).take 2).drop 1).step).take 24).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_6_correct]
  exact leaf078

end LangtonsAnt.RankPorts.ChartWork
