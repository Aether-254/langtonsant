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

private theorem leaf293 : (((cache_0_1_0_9_2_77).drop 2).take 1).good := (d (b 32 (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))) (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l)))))

theorem Exact136SmallJob293 : ((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  rw [cache_0_1_0_9_2_77_correct]
  exact leaf293

private theorem leaf298 : ((cache_0_1_0_9_3_3).take 58).good := (b 29 (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 l (b 4 l l))) (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 4 l l))))

theorem Exact136SmallJob298 : ((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 9).take 4).drop 2).drop 1).step).take 58).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_3_correct]
  rw [cache_0_1_0_9_3_3_correct]
  exact leaf298

end LangtonsAnt.RankPorts.ChartWork
