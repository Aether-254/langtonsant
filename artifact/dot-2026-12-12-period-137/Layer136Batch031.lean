import CacheLayer136d3

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf003 : ((((cache_0_0_1).drop 38).drop 19).take 10).good := (b 5 l (b 2 l (b 1 (d (b 6 l l)) l)))

theorem Exact136SmallJob003 : (((((((((((p136_0).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).take 10).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_1_correct]
  exact leaf003

private theorem leaf004 : (((((cache_0_0_1).drop 38).drop 19).drop 10).take 5).good := (b 2 (b 1 (d (b 9 (b 4 l l) (b 4 l l))) (d (b 3 l (b 2 (b 1 l (d (b 4 l l))) l)))) l)

theorem Exact136SmallJob004 : ((((((((((((p136_0).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).take 5).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_1_correct]
  exact leaf004

private theorem leaf005 : ((((((cache_0_0_1).drop 38).drop 19).drop 10).drop 5).take 2).good := l

theorem Exact136SmallJob005 : (((((((((((((p136_0).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).take 2).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_1_correct]
  exact leaf005

private theorem leaf006 : (((((((cache_0_0_1).drop 38).drop 19).drop 10).drop 5).drop 2).take 1).good := l

theorem Exact136SmallJob006 : ((((((((((((((p136_0).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).take 1).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_1_correct]
  exact leaf006

end LangtonsAnt.RankPorts.ChartWork
