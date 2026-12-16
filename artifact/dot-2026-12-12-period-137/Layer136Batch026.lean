import CacheLayer136d2

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf346 : ((((cache_1_0).drop 8).take 4).take 2).good := l

theorem Exact136SmallJob346 : ((((((p136_1).take 1).step).drop 8).take 4).take 2).good := by
  rw [cache_1_0_correct]
  exact leaf346

private theorem leaf347 : (((((cache_1_0).drop 8).take 4).drop 2).take 1).good := (d (b 5 (b 2 (b 1 (d (b 5 l l)) l) l) (b 2 (b 1 (d (b 5 l l)) l) l)))

theorem Exact136SmallJob347 : (((((((p136_1).take 1).step).drop 8).take 4).drop 2).take 1).good := by
  rw [cache_1_0_correct]
  exact leaf347

private theorem leaf354 : ((((cache_1_0).drop 8).drop 4).take 2).good := l

theorem Exact136SmallJob354 : ((((((p136_1).take 1).step).drop 8).drop 4).take 2).good := by
  rw [cache_1_0_correct]
  exact leaf354

private theorem leaf355 : (((((cache_1_0).drop 8).drop 4).drop 2).take 1).good := l

theorem Exact136SmallJob355 : (((((((p136_1).take 1).step).drop 8).drop 4).drop 2).take 1).good := by
  rw [cache_1_0_correct]
  exact leaf355

end LangtonsAnt.RankPorts.ChartWork
