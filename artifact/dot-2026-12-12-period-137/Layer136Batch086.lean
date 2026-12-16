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

private theorem leaf277 : ((((cache_0_1_0_9_2).drop 39).take 19).take 9).good := (b 4 (b 2 l (b 1 l (d (b 7 (b 3 l l) (b 4 l l))))) (b 2 l (b 1 l (b 1 (d (b 5 l l)) (d (b 9 (b 4 l l) (b 4 l l)))))))

theorem Exact136SmallJob277 : (((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).take 9).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  exact leaf277

private theorem leaf278 : ((((((cache_0_1_0_9_2).drop 39).take 19).drop 9).take 5).take 2).good := (b 1 l l)

theorem Exact136SmallJob278 : (((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).drop 9).take 5).take 2).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  exact leaf278

private theorem leaf279 : ((((((cache_0_1_0_9_2).drop 39).take 19).drop 9).take 5).drop 2).good := (b 1 (d (b 28 (b 14 (b 7 l l) (b 7 l l)) (b 14 (b 7 l l) (b 7 l l)))) (b 1 (d (b 12 (b 6 l l) (b 6 l l))) (d (b 4 l l))))

theorem Exact136SmallJob279 : (((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).drop 9).take 5).drop 2).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  exact leaf279

private theorem leaf282 : (((((((cache_0_1_0_9_2).drop 39).take 19).drop 9).drop 5).take 2).drop 1).good := l

theorem Exact136SmallJob282 : ((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).drop 9).drop 5).take 2).drop 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  exact leaf282

end LangtonsAnt.RankPorts.ChartWork
