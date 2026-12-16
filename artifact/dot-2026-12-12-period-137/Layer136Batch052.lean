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

private theorem leaf008 : ((cache_0_0_1_76).take 3).good := (b 1 (d (b 28 (b 14 (b 7 l l) (b 7 l l)) (b 14 (b 7 l l) (b 7 l l)))) (b 1 (d (b 7 l (b 4 l l))) l))

theorem Exact136SmallJob008 : (((((((((((((((((p136_0).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).take 3).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_1_correct]
  rw [cache_0_0_1_76_correct]
  exact leaf008

private theorem leaf009 : (((cache_0_0_1_76).drop 3).take 1).good := (d (b 40 (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l))) (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l)))))

theorem Exact136SmallJob009 : ((((((((((((((((((p136_0).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).take 1).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_1_correct]
  rw [cache_0_0_1_76_correct]
  exact leaf009

private theorem leaf012 : ((((cache_0_0_1_76).drop 3).drop 1).drop 1).good := l

theorem Exact136SmallJob012 : (((((((((((((((((((p136_0).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).drop 1).drop 1).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_1_correct]
  rw [cache_0_0_1_76_correct]
  exact leaf012

end LangtonsAnt.RankPorts.ChartWork
