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

private theorem leaf556 : (((cache_1_1_1_1_23_5_1_52).take 58).drop 29).good := (b 14 (b 7 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l l) (b 4 (b 2 l l) l)))

theorem Exact136SmallJob556 : (((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).drop 1).step).drop 45).take 23).take 11).drop 5).take 3).drop 1).drop 1).step).take 58).drop 29).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_1_correct]
  rw [cache_1_1_1_1_23_5_1_52_correct]
  exact leaf556

private theorem leaf557 : (((cache_1_1_1_1_23_5_1_52).drop 58).take 29).good := (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 4 l l)))

theorem Exact136SmallJob557 : (((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).drop 1).step).drop 45).take 23).take 11).drop 5).take 3).drop 1).drop 1).step).drop 58).take 29).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_1_correct]
  rw [cache_1_1_1_1_23_5_1_52_correct]
  exact leaf557

private theorem leaf558 : (((cache_1_1_1_1_23_5_1_52).drop 58).drop 29).good := (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l)))

theorem Exact136SmallJob558 : (((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).drop 1).step).drop 45).take 23).take 11).drop 5).take 3).drop 1).drop 1).step).drop 58).drop 29).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_1_correct]
  rw [cache_1_1_1_1_23_5_1_52_correct]
  exact leaf558

end LangtonsAnt.RankPorts.ChartWork
