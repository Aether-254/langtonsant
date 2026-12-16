import CacheLayer136d5

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf273 : (((cache_0_1_0_9_2).take 39).take 19).good := (b 9 (b 4 l (b 2 l (b 1 l l))) (b 5 l (b 2 (b 1 (d (b 9 (b 4 l l) (b 4 l l))) l) (b 1 l (b 1 l (d (b 8 (b 4 l l) (b 4 l l))))))))

theorem Exact136SmallJob273 : ((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 39).take 19).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  exact leaf273

private theorem leaf274 : (((((cache_0_1_0_9_2).take 39).drop 19).take 10).take 5).good := (b 2 (b 1 (d (b 7 (b 3 l l) (b 4 l l))) l) (b 1 l (b 1 (d (b 21 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l)))) l)))

theorem Exact136SmallJob274 : ((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 39).drop 19).take 10).take 5).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  exact leaf274

end LangtonsAnt.RankPorts.ChartWork
