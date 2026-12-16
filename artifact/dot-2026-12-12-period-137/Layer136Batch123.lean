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

private theorem leaf255 : (((((cache_0_1_0_9_0_194_14).drop 6).drop 3).drop 1).take 1).good := (d (b 5 (b 2 l (b 1 l (b 1 l (d (b 2 l l))))) l))

theorem Exact136SmallJob255 : ((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).drop 1).step).drop 6).drop 3).drop 1).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_14_correct]
  exact leaf255

private theorem leaf289 : (((cache_0_1_0_9_2_77_0).take 73).take 36).good := (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l)))

theorem Exact136SmallJob289 : (((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 73).take 36).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  rw [cache_0_1_0_9_2_77_correct]
  rw [cache_0_1_0_9_2_77_0_correct]
  exact leaf289

private theorem leaf290 : (((cache_0_1_0_9_2_77_0).take 73).drop 36).good := (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 5 l l)))

theorem Exact136SmallJob290 : (((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 73).drop 36).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  rw [cache_0_1_0_9_2_77_correct]
  rw [cache_0_1_0_9_2_77_0_correct]
  exact leaf290

end LangtonsAnt.RankPorts.ChartWork
