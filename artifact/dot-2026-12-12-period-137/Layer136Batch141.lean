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

private theorem leaf470 : (((((((((cache_1_1_1_1_23_4_2).drop 162).drop 81).take 40).take 20).take 10).drop 5).drop 2).take 1).good := l

theorem Exact136SmallJob470 : ((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).drop 2).take 1).step).drop 162).drop 81).take 40).take 20).take 10).drop 5).drop 2).take 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_4_correct]
  rw [cache_1_1_1_1_23_4_2_correct]
  exact leaf470

private theorem leaf471 : ((((((((((cache_1_1_1_1_23_4_2).drop 162).drop 81).take 40).take 20).take 10).drop 5).drop 2).drop 1).take 1).good := l

theorem Exact136SmallJob471 : (((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).drop 2).take 1).step).drop 162).drop 81).take 40).take 20).take 10).drop 5).drop 2).drop 1).take 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_4_correct]
  rw [cache_1_1_1_1_23_4_2_correct]
  exact leaf471

private theorem leaf474 : (((((((cache_1_1_1_1_23_4_2).drop 162).drop 81).take 40).take 20).drop 10).take 5).good := (b 2 (b 1 (d (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l)))) (d (b 8 (b 4 l l) (b 4 l l)))) (b 1 l l))

theorem Exact136SmallJob474 : ((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).drop 2).take 1).step).drop 162).drop 81).take 40).take 20).drop 10).take 5).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_4_correct]
  rw [cache_1_1_1_1_23_4_2_correct]
  exact leaf474

private theorem leaf475 : (((((((cache_1_1_1_1_23_4_2).drop 162).drop 81).take 40).take 20).drop 10).drop 5).good := l

theorem Exact136SmallJob475 : ((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).drop 2).take 1).step).drop 162).drop 81).take 40).take 20).drop 10).drop 5).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_4_correct]
  rw [cache_1_1_1_1_23_4_2_correct]
  exact leaf475

end LangtonsAnt.RankPorts.ChartWork
