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

private theorem leaf039 : ((cache_0_0_6).drop 4).good := (b 2 (b 1 l (d (b 11 (b 5 l l) (b 5 l l)))) (b 1 l (d (b 14 (b 7 l l) (b 7 (b 3 l l) l)))))

theorem Exact136SmallJob039 : (((((((((p136_0).take 1).step).take 8).drop 4).drop 2).take 1).step).drop 4).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_6_correct]
  exact leaf039

private theorem leaf042 : (((cache_0_0_9).take 4).take 2).good := (b 1 l (d (b 34 (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))) (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 8 l l)))))

theorem Exact136SmallJob042 : ((((((((((p136_0).take 1).step).drop 8).take 4).take 2).drop 1).step).take 4).take 2).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_9_correct]
  exact leaf042

private theorem leaf043 : (((cache_0_0_9).take 4).drop 2).good := (b 1 l (d (b 11 (b 5 l l) (b 5 l l))))

theorem Exact136SmallJob043 : ((((((((((p136_0).take 1).step).drop 8).take 4).take 2).drop 1).step).take 4).drop 2).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_9_correct]
  exact leaf043

end LangtonsAnt.RankPorts.ChartWork
