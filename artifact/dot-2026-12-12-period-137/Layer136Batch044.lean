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

private theorem leaf349 : (((cache_1_0_11).take 14).drop 7).good := (b 3 (b 1 l (b 1 (d (b 4 l l)) l)) l)

theorem Exact136SmallJob349 : ((((((((((p136_1).take 1).step).drop 8).take 4).drop 2).drop 1).step).take 14).drop 7).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_11_correct]
  exact leaf349

private theorem leaf350 : (((cache_1_0_11).drop 14).take 7).good := (b 3 l (b 2 l (b 1 l (d (b 13 (b 6 l (b 3 l l)) (b 7 (b 3 l l) l))))))

theorem Exact136SmallJob350 : ((((((((((p136_1).take 1).step).drop 8).take 4).drop 2).drop 1).step).drop 14).take 7).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_11_correct]
  exact leaf350

private theorem leaf351 : ((((cache_1_0_11).drop 14).drop 7).take 3).good := (b 1 (d (b 6 l l)) l)

theorem Exact136SmallJob351 : (((((((((((p136_1).take 1).step).drop 8).take 4).drop 2).drop 1).step).drop 14).drop 7).take 3).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_11_correct]
  exact leaf351

private theorem leaf352 : (((((cache_1_0_11).drop 14).drop 7).drop 3).take 2).good := (b 1 (d (b 2 l (b 1 l l))) l)

theorem Exact136SmallJob352 : ((((((((((((p136_1).take 1).step).drop 8).take 4).drop 2).drop 1).step).drop 14).drop 7).drop 3).take 2).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_11_correct]
  exact leaf352

end LangtonsAnt.RankPorts.ChartWork
