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

private theorem leaf538 : (((cache_1_1_1_1_23_5_1_30).drop 60).take 30).good := (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l)))

theorem Exact136SmallJob538 : ((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).drop 1).step).take 45).drop 22).take 11).drop 5).drop 3).take 1).step).drop 60).take 30).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_1_correct]
  rw [cache_1_1_1_1_23_5_1_30_correct]
  exact leaf538

private theorem leaf539 : (((cache_1_1_1_1_23_5_1_30).drop 60).drop 30).good := (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l)))

theorem Exact136SmallJob539 : ((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).drop 1).step).take 45).drop 22).take 11).drop 5).drop 3).take 1).step).drop 60).drop 30).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_1_correct]
  rw [cache_1_1_1_1_23_5_1_30_correct]
  exact leaf539

private theorem leaf542 : ((cache_1_1_1_1_23_5_1_34).take 22).good := (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 5 (b 2 l l) (b 3 l l)))

theorem Exact136SmallJob542 : ((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).drop 1).step).take 45).drop 22).drop 11).take 6).take 3).drop 1).take 1).step).take 22).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_1_correct]
  rw [cache_1_1_1_1_23_5_1_34_correct]
  exact leaf542

end LangtonsAnt.RankPorts.ChartWork
