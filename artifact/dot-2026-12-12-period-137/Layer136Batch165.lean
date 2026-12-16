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

private theorem leaf215 : ((cache_0_1_0_9_0_194_12_31).drop 1).good := (d (b 2 l (b 1 (d (b 24 (b 12 (b 6 l l) (b 6 l l)) (b 12 (b 6 l l) (b 6 l l)))) l)))

theorem Exact136SmallJob215 : (((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 16).drop 8).drop 4).drop 2).drop 1).step).drop 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_12_correct]
  rw [cache_0_1_0_9_0_194_12_31_correct]
  exact leaf215

private theorem leaf217 : ((cache_0_1_0_9_0_194_13_6).take 21).good := (b 10 (b 5 l l) (b 5 l l))

theorem Exact136SmallJob217 : (((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).take 1).step).drop 6).take 3).take 1).step).take 21).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_13_correct]
  rw [cache_0_1_0_9_0_194_13_6_correct]
  exact leaf217

private theorem leaf218 : (((cache_0_1_0_9_0_194_13_6).drop 21).take 11).good := (b 5 l l)

theorem Exact136SmallJob218 : ((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).take 1).step).drop 6).take 3).take 1).step).drop 21).take 11).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_13_correct]
  rw [cache_0_1_0_9_0_194_13_6_correct]
  exact leaf218

private theorem leaf219 : ((((cache_0_1_0_9_0_194_13_6).drop 21).drop 11).take 5).good := l

theorem Exact136SmallJob219 : (((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).take 1).step).drop 6).take 3).take 1).step).drop 21).drop 11).take 5).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_13_correct]
  rw [cache_0_1_0_9_0_194_13_6_correct]
  exact leaf219

end LangtonsAnt.RankPorts.ChartWork
