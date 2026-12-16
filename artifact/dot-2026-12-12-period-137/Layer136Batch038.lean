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

private theorem leaf048 : (((((cache_0_0_10).drop 5).drop 2).drop 1).take 1).good := l

theorem Exact136SmallJob048 : ((((((((((((p136_0).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).drop 1).take 1).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_10_correct]
  exact leaf048

private theorem leaf059 : ((((cache_0_1_0).take 5).take 2).take 1).good := (d (b 14 (b 7 (b 3 l l) l) (b 7 l l)))

theorem Exact136SmallJob059 : (((((((((p136_0).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  exact leaf059

private theorem leaf063 : ((((cache_0_1_0).take 5).drop 2).take 1).good := l

theorem Exact136SmallJob063 : (((((((((p136_0).drop 1).step).take 2).take 1).step).take 5).drop 2).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  exact leaf063

private theorem leaf064 : (((((cache_0_1_0).take 5).drop 2).drop 1).take 1).good := (d (b 24 (b 12 (b 6 (b 3 l l) l) (b 6 (b 3 (b 1 l (b 1 l (d l))) l) l)) (b 12 (b 6 l l) (b 6 (b 3 l l) l))))

theorem Exact136SmallJob064 : ((((((((((p136_0).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  exact leaf064

end LangtonsAnt.RankPorts.ChartWork
