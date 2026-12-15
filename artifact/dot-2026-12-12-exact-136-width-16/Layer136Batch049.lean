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

private theorem leaf630 : ((((cache_2_0_2).drop 38).drop 19).take 10).good := (b 5 (b 2 l l) (b 2 (b 1 l l) (b 1 l (b 1 l l))))

theorem Exact136SmallJob630 : (((((((((((p136_2).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).take 10).good := by
  rw [cache_2_0_correct]
  rw [cache_2_0_2_correct]
  exact leaf630

private theorem leaf631 : ((((cache_2_0_2).drop 38).drop 19).drop 10).good := (b 5 l (b 2 (b 1 l l) (b 1 l (b 1 l (d (b 2 (b 1 l (d (b 7 l (b 4 l l)))) (b 1 l (b 1 (d (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) l))) l))))))))

theorem Exact136SmallJob631 : (((((((((((p136_2).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).good := by
  rw [cache_2_0_correct]
  rw [cache_2_0_2_correct]
  exact leaf631

private theorem leaf638 : ((((cache_2_1_0).take 5).take 2).take 1).good := (d (b 14 (b 7 (b 3 l l) l) (b 7 l l)))

theorem Exact136SmallJob638 : (((((((((p136_2).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  exact leaf638

private theorem leaf641 : ((((cache_2_1_0).take 5).drop 2).take 1).good := l

theorem Exact136SmallJob641 : (((((((((p136_2).drop 1).step).take 2).take 1).step).take 5).drop 2).take 1).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  exact leaf641

end LangtonsAnt.RankPorts.ChartWork
