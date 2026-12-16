import CacheLayer136d4

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf050 : ((((cache_0_0_10_9).take 6).drop 3).take 1).good := l

theorem Exact136SmallJob050 : ((((((((((((((((p136_0).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 6).drop 3).take 1).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_10_correct]
  rw [cache_0_0_10_9_correct]
  exact leaf050

private theorem leaf051 : (((((cache_0_0_10_9).take 6).drop 3).drop 1).take 1).good := l

theorem Exact136SmallJob051 : (((((((((((((((((p136_0).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 6).drop 3).drop 1).take 1).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_10_correct]
  rw [cache_0_0_10_9_correct]
  exact leaf051

private theorem leaf054 : (((cache_0_0_10_9).drop 6).take 3).good := (b 1 l (b 1 (d (b 15 (b 7 l (b 4 l l)) (b 7 l (b 4 l l)))) l))

theorem Exact136SmallJob054 : (((((((((((((((p136_0).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 6).take 3).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_10_correct]
  rw [cache_0_0_10_9_correct]
  exact leaf054

private theorem leaf055 : ((((cache_0_0_10_9).drop 6).drop 3).take 1).good := (d (b 21 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) l)))

theorem Exact136SmallJob055 : ((((((((((((((((p136_0).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 6).drop 3).take 1).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_10_correct]
  rw [cache_0_0_10_9_correct]
  exact leaf055

end LangtonsAnt.RankPorts.ChartWork
