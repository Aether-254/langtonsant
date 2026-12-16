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

private theorem leaf341 : (((cache_1_0_7).take 14).drop 7).good := (b 3 l (b 2 l (b 1 (d (b 2 l (b 1 l (b 1 l l)))) l)))

theorem Exact136SmallJob341 : ((((((((((p136_1).take 1).step).take 8).drop 4).drop 2).drop 1).step).take 14).drop 7).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_7_correct]
  exact leaf341

private theorem leaf342 : (((cache_1_0_7).drop 14).take 7).good := (b 3 (b 1 l (b 1 (d (b 4 l l)) l)) l)

theorem Exact136SmallJob342 : ((((((((((p136_1).take 1).step).take 8).drop 4).drop 2).drop 1).step).drop 14).take 7).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_7_correct]
  exact leaf342

private theorem leaf343 : ((((cache_1_0_7).drop 14).drop 7).take 3).good := (b 1 (d (b 13 (b 6 l l) (b 7 (b 3 l l) l))) l)

theorem Exact136SmallJob343 : (((((((((((p136_1).take 1).step).take 8).drop 4).drop 2).drop 1).step).drop 14).drop 7).take 3).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_7_correct]
  exact leaf343

private theorem leaf344 : (((((cache_1_0_7).drop 14).drop 7).drop 3).take 2).good := (b 1 (d (b 6 l l)) l)

theorem Exact136SmallJob344 : ((((((((((((p136_1).take 1).step).take 8).drop 4).drop 2).drop 1).step).drop 14).drop 7).drop 3).take 2).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_7_correct]
  exact leaf344

end LangtonsAnt.RankPorts.ChartWork
