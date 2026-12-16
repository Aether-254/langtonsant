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

private theorem leaf369 : ((((((cache_1_1_1_0).take 19).drop 9).take 5).drop 2).take 1).good := l

theorem Exact136SmallJob369 : (((((((((((((p136_1).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).take 5).drop 2).take 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_0_correct]
  exact leaf369

private theorem leaf370 : (((((((cache_1_1_1_0).take 19).drop 9).take 5).drop 2).drop 1).take 1).good := l

theorem Exact136SmallJob370 : ((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).take 5).drop 2).drop 1).take 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_0_correct]
  exact leaf370

private theorem leaf373 : (((((cache_1_1_1_0).take 19).drop 9).drop 5).take 2).good := (b 1 (d (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l (b 2 l l)) (b 4 l l)))) l)

theorem Exact136SmallJob373 : ((((((((((((p136_1).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).drop 5).take 2).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_0_correct]
  exact leaf373

private theorem leaf374 : ((((((cache_1_1_1_0).take 19).drop 9).drop 5).drop 2).take 1).good := (d (b 31 (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))) (b 16 (b 8 l l) (b 8 l l))))

theorem Exact136SmallJob374 : (((((((((((((p136_1).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).drop 5).drop 2).take 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_0_correct]
  exact leaf374

end LangtonsAnt.RankPorts.ChartWork
