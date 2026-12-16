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

private theorem leaf328 : ((cache_0_1_1_1).drop 12).good := l

theorem Exact136SmallJob328 : (((((((((p136_0).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_1_correct]
  rw [cache_0_1_1_1_correct]
  exact leaf328

private theorem leaf359 : ((cache_1_1_0_0).take 55).good := (b 27 (b 13 (b 6 l (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))) (b 14 (b 7 (b 3 l l) l) (b 7 (b 3 l l) (b 3 l l))))

theorem Exact136SmallJob359 : (((((((((((p136_1).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).step).take 55).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_0_correct]
  rw [cache_1_1_0_0_correct]
  exact leaf359

private theorem leaf360 : ((cache_1_1_0_0).drop 55).good := (b 27 (b 13 (b 6 l (b 3 l l)) (b 7 (b 3 l l) (b 3 l (b 2 l (b 1 l (d (b 6 l l))))))) (b 14 (b 7 (b 3 l l) l) (b 7 (b 3 l l) l)))

theorem Exact136SmallJob360 : (((((((((((p136_1).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).step).drop 55).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_0_correct]
  rw [cache_1_1_0_0_correct]
  exact leaf360

private theorem leaf364 : (((((cache_1_1_1_0).take 19).take 9).take 4).take 2).good := l

theorem Exact136SmallJob364 : ((((((((((((p136_1).drop 1).step).take 2).drop 1).step).take 1).step).take 19).take 9).take 4).take 2).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_0_correct]
  exact leaf364

end LangtonsAnt.RankPorts.ChartWork
