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

private theorem leaf010 : ((cache_0_0_1_76_4).take 52).good := (b 26 (b 13 (b 6 l l) (b 6 l l)) (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 (b 1 l l) l) l)))

theorem Exact136SmallJob010 : (((((((((((((((((((((p136_0).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 52).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_1_correct]
  rw [cache_0_0_1_76_correct]
  rw [cache_0_0_1_76_4_correct]
  exact leaf010

private theorem leaf011 : ((cache_0_0_1_76_4).drop 52).good := (b 26 (b 13 (b 6 l l) (b 6 l l)) (b 13 (b 6 l l) (b 6 l l)))

theorem Exact136SmallJob011 : (((((((((((((((((((((p136_0).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).drop 1).take 1).step).drop 52).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_1_correct]
  rw [cache_0_0_1_76_correct]
  rw [cache_0_0_1_76_4_correct]
  exact leaf011

private theorem leaf023 : ((cache_0_0_2_76_3).take 52).good := (b 26 (b 13 (b 6 l l) (b 6 l l)) (b 13 (b 6 l l) (b 6 l l)))

theorem Exact136SmallJob023 : ((((((((((((((((((((p136_0).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).take 1).step).take 52).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_2_correct]
  rw [cache_0_0_2_76_correct]
  rw [cache_0_0_2_76_3_correct]
  exact leaf023

end LangtonsAnt.RankPorts.ChartWork
