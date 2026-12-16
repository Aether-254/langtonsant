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

private theorem leaf544 : ((((((((cache_1_1_1_1_23_5_1).take 45).drop 22).drop 11).take 6).take 3).drop 1).drop 1).good := l

theorem Exact136SmallJob544 : ((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).drop 1).step).take 45).drop 22).drop 11).take 6).take 3).drop 1).drop 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_1_correct]
  exact leaf544

private theorem leaf545 : ((((((cache_1_1_1_1_23_5_1).take 45).drop 22).drop 11).take 6).drop 3).good := l

theorem Exact136SmallJob545 : ((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).drop 1).step).take 45).drop 22).drop 11).take 6).drop 3).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_1_correct]
  exact leaf545

private theorem leaf546 : ((((((cache_1_1_1_1_23_5_1).take 45).drop 22).drop 11).drop 6).take 3).good := l

theorem Exact136SmallJob546 : ((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).drop 1).step).take 45).drop 22).drop 11).drop 6).take 3).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_1_correct]
  exact leaf546

private theorem leaf551 : (((((((cache_1_1_1_1_23_5_1).take 45).drop 22).drop 11).drop 6).drop 3).drop 1).good := l

theorem Exact136SmallJob551 : (((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).drop 1).step).take 45).drop 22).drop 11).drop 6).drop 3).drop 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_1_correct]
  exact leaf551

end LangtonsAnt.RankPorts.ChartWork
