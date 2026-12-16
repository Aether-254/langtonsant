import CacheLayer136d6

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf119 : (((cache_0_1_0_9_0_194).drop 7).take 4).good := l

theorem Exact136SmallJob119 : (((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).take 4).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  exact leaf119

private theorem leaf280 : ((cache_0_1_0_9_2_53).take 32).good := (b 16 (b 8 (b 4 (b 2 l l) l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l)))

theorem Exact136SmallJob280 : ((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).drop 9).drop 5).take 2).take 1).step).take 32).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  rw [cache_0_1_0_9_2_53_correct]
  exact leaf280

private theorem leaf281 : ((cache_0_1_0_9_2_53).drop 32).good := (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 (b 2 l (b 1 (d l) l)) l) (b 4 (b 2 l l) l)))

theorem Exact136SmallJob281 : ((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).drop 9).drop 5).take 2).take 1).step).drop 32).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  rw [cache_0_1_0_9_2_53_correct]
  exact leaf281

private theorem leaf292 : (((cache_0_1_0_9_2_77).take 2).drop 1).good := (d (b 22 (b 11 (b 5 l l) (b 5 l l)) (b 11 (b 5 l l) (b 5 l l))))

theorem Exact136SmallJob292 : ((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).take 2).drop 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_2_correct]
  rw [cache_0_1_0_9_2_77_correct]
  exact leaf292

end LangtonsAnt.RankPorts.ChartWork
