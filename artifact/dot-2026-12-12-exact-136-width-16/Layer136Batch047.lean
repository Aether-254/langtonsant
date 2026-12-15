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

private theorem leaf363 : ((cache_1_1_0).drop 5).good := (b 2 (b 1 (d (b 10 (b 5 l l) (b 5 l (b 2 (b 1 l (d (b 11 (b 5 l l) (b 5 l l)))) (b 1 (d (b 4 l l)) l))))) l) l)

theorem Exact136SmallJob363 : (((((((p136_1).drop 1).step).take 2).take 1).step).drop 5).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_0_correct]
  exact leaf363

private theorem leaf623 : ((cache_2_0_1).take 38).good := (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 9 (b 4 l l) (b 5 l l)))

theorem Exact136SmallJob623 : (((((((((p136_2).take 1).step).take 8).take 4).take 2).drop 1).step).take 38).good := by
  rw [cache_2_0_correct]
  rw [cache_2_0_1_correct]
  exact leaf623

private theorem leaf624 : (((cache_2_0_1).drop 38).take 19).good := (b 9 (b 4 l l) (b 5 l (b 2 l (b 1 l (b 1 l l)))))

theorem Exact136SmallJob624 : ((((((((((p136_2).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).take 19).good := by
  rw [cache_2_0_correct]
  rw [cache_2_0_1_correct]
  exact leaf624

private theorem leaf625 : ((((cache_2_0_1).drop 38).drop 19).take 10).good := (b 5 l (b 2 l l))

theorem Exact136SmallJob625 : (((((((((((p136_2).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).take 10).good := by
  rw [cache_2_0_correct]
  rw [cache_2_0_1_correct]
  exact leaf625

end LangtonsAnt.RankPorts.ChartWork
