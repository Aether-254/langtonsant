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

private theorem leaf502 : (((cache_1_1_1_1_23_5_0_153).take 60).take 30).good := (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l)))

theorem Exact136SmallJob502 : ((((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).take 1).step).drop 93).drop 47).take 23).drop 11).take 6).take 3).drop 1).drop 1).step).take 60).take 30).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_0_correct]
  rw [cache_1_1_1_1_23_5_0_153_correct]
  exact leaf502

private theorem leaf503 : (((cache_1_1_1_1_23_5_0_153).take 60).drop 30).good := (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l)))

theorem Exact136SmallJob503 : ((((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).take 1).step).drop 93).drop 47).take 23).drop 11).take 6).take 3).drop 1).drop 1).step).take 60).drop 30).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_0_correct]
  rw [cache_1_1_1_1_23_5_0_153_correct]
  exact leaf503

end LangtonsAnt.RankPorts.ChartWork
