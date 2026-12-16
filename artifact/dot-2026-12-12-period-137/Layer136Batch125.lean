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

private theorem leaf295 : ((cache_0_1_0_9_2_77_3).drop 33).good := (b 16 (b 8 (b 4 l l) (b 4 (b 2 (b 1 (d (b 3 l (b 1 (d (b 1 (d (b 6 l l)) l)) l))) l) l) l)) (b 8 l (b 4 (b 2 (b 1 (d (b 7 (b 3 l l) (b 3 l l))) l) l) l)))

theorem Exact136SmallJob295 : ((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 33).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  rw [cache_0_1_0_9_2_77_correct]
  rw [cache_0_1_0_9_2_77_3_correct]
  exact leaf295

private theorem leaf398 : ((((cache_1_1_1_1_11_9_0).take 118).take 59).take 29).good := (b 14 (b 7 l l) (b 7 l l))

theorem Exact136SmallJob398 : ((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).take 2).take 1).step).take 118).take 59).take 29).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_0_correct]
  exact leaf398

private theorem leaf399 : ((((cache_1_1_1_1_11_9_0).take 118).take 59).drop 29).good := (b 15 (b 7 l (b 4 l l)) (b 7 (b 3 l (b 2 (b 1 l (d (b 3 l l))) (b 1 (d (b 5 l l)) l))) (b 4 l (b 2 l (b 1 (d (b 4 l l)) l)))))

theorem Exact136SmallJob399 : ((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).take 2).take 1).step).take 118).take 59).drop 29).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_0_correct]
  exact leaf399

end LangtonsAnt.RankPorts.ChartWork
