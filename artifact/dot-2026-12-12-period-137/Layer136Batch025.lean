import CacheLayer136d2

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf330 : ((((cache_1_0).take 8).take 4).take 2).good := (b 1 l (d (b 27 (b 13 (b 6 l l) (b 7 l l)) (b 14 (b 7 l l) l))))

theorem Exact136SmallJob330 : ((((((p136_1).take 1).step).take 8).take 4).take 2).good := by
  rw [cache_1_0_correct]
  exact leaf330

private theorem leaf331 : (((((cache_1_0).take 8).take 4).drop 2).take 1).good := (d (b 27 (b 13 (b 6 l l) (b 7 l l)) (b 14 (b 7 l l) l)))

theorem Exact136SmallJob331 : (((((((p136_1).take 1).step).take 8).take 4).drop 2).take 1).good := by
  rw [cache_1_0_correct]
  exact leaf331

private theorem leaf338 : ((((cache_1_0).take 8).drop 4).take 2).good := (b 1 l (d (b 5 (b 2 (b 1 (d (b 5 l l)) l) (b 1 l (b 1 (d (b 5 l l)) l))) l)))

theorem Exact136SmallJob338 : ((((((p136_1).take 1).step).take 8).drop 4).take 2).good := by
  rw [cache_1_0_correct]
  exact leaf338

private theorem leaf339 : (((((cache_1_0).take 8).drop 4).drop 2).take 1).good := l

theorem Exact136SmallJob339 : (((((((p136_1).take 1).step).take 8).drop 4).drop 2).take 1).good := by
  rw [cache_1_0_correct]
  exact leaf339

end LangtonsAnt.RankPorts.ChartWork
