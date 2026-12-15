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

private theorem leaf642 : (((((cache_2_1_0).take 5).drop 2).drop 1).take 1).good := (d (b 18 (b 9 (b 4 l (b 2 l (b 1 l (b 1 l (d l))))) (b 4 (b 2 l l) l)) (b 9 (b 4 l l) (b 4 l l))))

theorem Exact136SmallJob642 : ((((((((((p136_2).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).take 1).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  exact leaf642

private theorem leaf646 : (((cache_2_1_0).drop 5).take 2).good := (b 1 (d (b 4 l l)) (d (b 18 (b 9 (b 4 l (b 2 l (b 1 l l))) (b 4 l (b 2 l l))) (b 9 (b 4 l (b 2 l (b 1 l (b 1 l l)))) (b 4 l (b 2 (b 1 l (d (b 4 l l))) (b 1 l l)))))))

theorem Exact136SmallJob646 : ((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).take 2).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  exact leaf646

private theorem leaf647 : ((((cache_2_1_0).drop 5).drop 2).take 1).good := l

theorem Exact136SmallJob647 : (((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).take 1).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  exact leaf647

end LangtonsAnt.RankPorts.ChartWork
