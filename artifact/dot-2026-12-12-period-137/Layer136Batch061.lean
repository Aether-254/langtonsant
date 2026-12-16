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

private theorem leaf322 : (((((cache_0_1_1_1).take 12).take 6).take 3).take 1).good := l

theorem Exact136SmallJob322 : ((((((((((((p136_0).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).take 3).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_1_correct]
  rw [cache_0_1_1_1_correct]
  exact leaf322

private theorem leaf325 : ((((((cache_0_1_1_1).take 12).take 6).take 3).drop 1).drop 1).good := (d (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l))))

theorem Exact136SmallJob325 : (((((((((((((p136_0).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).take 3).drop 1).drop 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_1_correct]
  rw [cache_0_1_1_1_correct]
  exact leaf325

private theorem leaf326 : ((((cache_0_1_1_1).take 12).take 6).drop 3).good := (b 1 l (b 1 l (d (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l))))))

theorem Exact136SmallJob326 : (((((((((((p136_0).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).drop 3).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_1_correct]
  rw [cache_0_1_1_1_correct]
  exact leaf326

private theorem leaf327 : (((cache_0_1_1_1).take 12).drop 6).good := (b 3 (b 1 (d (b 9 (b 4 l l) l)) l) l)

theorem Exact136SmallJob327 : ((((((((((p136_0).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_1_correct]
  rw [cache_0_1_1_1_correct]
  exact leaf327

end LangtonsAnt.RankPorts.ChartWork
