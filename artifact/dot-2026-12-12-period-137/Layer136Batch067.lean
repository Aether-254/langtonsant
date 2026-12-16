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

private theorem leaf384 : (((((cache_1_1_1_1).take 12).drop 6).take 3).drop 1).good := (b 1 (d (b 42 (b 21 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l))) (b 21 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) l)))) l)

theorem Exact136SmallJob384 : ((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).take 3).drop 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  exact leaf384

private theorem leaf388 : ((((((cache_1_1_1_1).take 12).drop 6).drop 3).drop 1).take 1).good := l

theorem Exact136SmallJob388 : (((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).take 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  exact leaf388

private theorem leaf442 : (((cache_1_1_1_1).drop 12).take 6).good := l

theorem Exact136SmallJob442 : ((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).take 6).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  exact leaf442

private theorem leaf443 : ((((cache_1_1_1_1).drop 12).drop 6).take 3).good := l

theorem Exact136SmallJob443 : (((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).take 3).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  exact leaf443

end LangtonsAnt.RankPorts.ChartWork
