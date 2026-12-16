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

private theorem leaf079 : ((cache_0_1_0_6).drop 24).good := (b 12 (b 6 l l) (b 6 (b 3 (b 1 l (b 1 l (d (b 6 l l)))) (b 1 l (b 1 l l))) (b 3 (b 1 l (b 1 l (d (b 7 l l)))) (b 1 l (b 1 (d (b 5 l l)) l)))))

theorem Exact136SmallJob079 : (((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).take 2).drop 1).step).drop 24).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_6_correct]
  exact leaf079

private theorem leaf081 : ((cache_0_1_0_8).take 12).good := (b 6 l l)

theorem Exact136SmallJob081 : ((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).take 1).step).take 12).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_8_correct]
  exact leaf081

private theorem leaf082 : (((cache_0_1_0_8).drop 12).take 6).good := (b 3 (b 1 l (b 1 l (d (b 5 l l)))) (b 1 l (b 1 (d (b 4 l l)) l)))

theorem Exact136SmallJob082 : (((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).take 1).step).drop 12).take 6).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_8_correct]
  exact leaf082

private theorem leaf083 : (((((cache_0_1_0_8).drop 12).drop 6).take 3).take 1).good := l

theorem Exact136SmallJob083 : (((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).take 1).step).drop 12).drop 6).take 3).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_8_correct]
  exact leaf083

end LangtonsAnt.RankPorts.ChartWork
