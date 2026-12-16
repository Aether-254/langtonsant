import CacheLayer136d8

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf434 : ((((cache_1_1_1_1_11_9_2_158).drop 24).drop 12).drop 6).good := l

theorem Exact136SmallJob434 : (((((((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).drop 88).drop 44).drop 22).take 11).take 5).drop 2).drop 1).drop 1).step).drop 24).drop 12).drop 6).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_2_correct]
  rw [cache_1_1_1_1_11_9_2_158_correct]
  exact leaf434

private theorem leaf472 : ((cache_1_1_1_1_23_4_2_252).take 49).good := (b 24 (b 12 (b 6 (b 3 l l) l) (b 6 l l)) (b 12 (b 6 l (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))))

theorem Exact136SmallJob472 : (((((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).drop 2).take 1).step).drop 162).drop 81).take 40).take 20).take 10).drop 5).drop 2).drop 1).drop 1).step).take 49).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_4_correct]
  rw [cache_1_1_1_1_23_4_2_correct]
  rw [cache_1_1_1_1_23_4_2_252_correct]
  exact leaf472

private theorem leaf473 : ((cache_1_1_1_1_23_4_2_252).drop 49).good := (b 24 (b 12 (b 6 l l) (b 6 l l)) (b 12 (b 6 l l) (b 6 l l)))

theorem Exact136SmallJob473 : (((((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).drop 2).take 1).step).drop 162).drop 81).take 40).take 20).take 10).drop 5).drop 2).drop 1).drop 1).step).drop 49).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_4_correct]
  rw [cache_1_1_1_1_23_4_2_correct]
  rw [cache_1_1_1_1_23_4_2_252_correct]
  exact leaf473

end LangtonsAnt.RankPorts.ChartWork
