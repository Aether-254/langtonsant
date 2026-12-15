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

private theorem leaf447 : ((((((cache_1_1_1_1).drop 12).drop 6).drop 3).drop 1).take 1).good := l

theorem Exact136SmallJob447 : (((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).take 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  exact leaf447

private theorem leaf639 : ((cache_2_1_0_1).take 72).good := (b 36 (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l))) (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) l)))

theorem Exact136SmallJob639 : (((((((((((p136_2).drop 1).step).take 2).take 1).step).take 5).take 2).drop 1).step).take 72).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_1_correct]
  exact leaf639

private theorem leaf640 : ((cache_2_1_0_1).drop 72).good := (b 36 (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l))) (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) l)))

theorem Exact136SmallJob640 : (((((((((((p136_2).drop 1).step).take 2).take 1).step).take 5).take 2).drop 1).step).drop 72).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_1_correct]
  exact leaf640

end LangtonsAnt.RankPorts.ChartWork
