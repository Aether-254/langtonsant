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

private theorem leaf000 : (((((cache_0_0).take 8).take 4).take 2).take 1).good := l

theorem Exact136SmallJob000 : (((((((p136_0).take 1).step).take 8).take 4).take 2).take 1).good := by
  rw [cache_0_0_correct]
  exact leaf000

private theorem leaf026 : (((((cache_0_0).take 8).take 4).drop 2).drop 1).good := l

theorem Exact136SmallJob026 : (((((((p136_0).take 1).step).take 8).take 4).drop 2).drop 1).good := by
  rw [cache_0_0_correct]
  exact leaf026

private theorem leaf027 : (((((cache_0_0).take 8).drop 4).take 2).take 1).good := l

theorem Exact136SmallJob027 : (((((((p136_0).take 1).step).take 8).drop 4).take 2).take 1).good := by
  rw [cache_0_0_correct]
  exact leaf027

private theorem leaf040 : (((((cache_0_0).take 8).drop 4).drop 2).drop 1).good := l

theorem Exact136SmallJob040 : (((((((p136_0).take 1).step).take 8).drop 4).drop 2).drop 1).good := by
  rw [cache_0_0_correct]
  exact leaf040

end LangtonsAnt.RankPorts.ChartWork
