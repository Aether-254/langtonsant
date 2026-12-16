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

private theorem leaf044 : ((cache_0_0_9).drop 4).good := (b 2 (b 1 l (d (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) l)))) (b 1 l (d (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 l l)))))

theorem Exact136SmallJob044 : (((((((((p136_0).take 1).step).drop 8).take 4).take 2).drop 1).step).drop 4).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_9_correct]
  exact leaf044

private theorem leaf045 : ((cache_0_0_10).take 5).good := (b 2 l (b 1 (d (b 6 l l)) (b 1 l (d l))))

theorem Exact136SmallJob045 : (((((((((p136_0).take 1).step).drop 8).take 4).drop 2).take 1).step).take 5).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_10_correct]
  exact leaf045

private theorem leaf046 : (((cache_0_0_10).drop 5).take 2).good := l

theorem Exact136SmallJob046 : ((((((((((p136_0).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).take 2).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_10_correct]
  exact leaf046

private theorem leaf047 : ((((cache_0_0_10).drop 5).drop 2).take 1).good := (d (b 27 (b 13 (b 6 l l) (b 7 l l)) (b 13 (b 6 l l) (b 7 l l))))

theorem Exact136SmallJob047 : (((((((((((p136_0).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).take 1).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_10_correct]
  exact leaf047

end LangtonsAnt.RankPorts.ChartWork
