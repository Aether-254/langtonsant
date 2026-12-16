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

private theorem leaf496 : (((((cache_1_1_1_1_23_5_0).drop 93).take 47).drop 23).take 12).good := (b 6 (b 3 (b 1 l (b 1 l (d (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l)))))) l) l)

theorem Exact136SmallJob496 : (((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).take 1).step).drop 93).take 47).drop 23).take 12).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_0_correct]
  exact leaf496

private theorem leaf497 : (((((cache_1_1_1_1_23_5_0).drop 93).take 47).drop 23).drop 12).good := (b 6 l (b 3 l (b 1 l (b 1 (d (b 4 l l)) l))))

theorem Exact136SmallJob497 : (((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).take 1).step).drop 93).take 47).drop 23).drop 12).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_0_correct]
  exact leaf497

private theorem leaf498 : ((((((cache_1_1_1_1_23_5_0).drop 93).drop 47).take 23).take 11).take 5).good := (b 2 (b 1 (d (b 8 (b 4 l l) (b 4 l l))) l) l)

theorem Exact136SmallJob498 : ((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).take 1).step).drop 93).drop 47).take 23).take 11).take 5).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_0_correct]
  exact leaf498

end LangtonsAnt.RankPorts.ChartWork
