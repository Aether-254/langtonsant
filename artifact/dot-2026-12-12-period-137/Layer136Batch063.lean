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

private theorem leaf365 : ((((((cache_1_1_1_0).take 19).take 9).take 4).drop 2).take 1).good := (d (b 4 l l))

theorem Exact136SmallJob365 : (((((((((((((p136_1).drop 1).step).take 2).drop 1).step).take 1).step).take 19).take 9).take 4).drop 2).take 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_0_correct]
  exact leaf365

private theorem leaf366 : ((((((cache_1_1_1_0).take 19).take 9).take 4).drop 2).drop 1).good := (d (b 26 (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l)))))

theorem Exact136SmallJob366 : (((((((((((((p136_1).drop 1).step).take 2).drop 1).step).take 1).step).take 19).take 9).take 4).drop 2).drop 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_0_correct]
  exact leaf366

private theorem leaf367 : ((((cache_1_1_1_0).take 19).take 9).drop 4).good := l

theorem Exact136SmallJob367 : (((((((((((p136_1).drop 1).step).take 2).drop 1).step).take 1).step).take 19).take 9).drop 4).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_0_correct]
  exact leaf367

private theorem leaf368 : (((((cache_1_1_1_0).take 19).drop 9).take 5).take 2).good := (b 1 (d (b 8 (b 4 l l) (b 4 l l))) l)

theorem Exact136SmallJob368 : ((((((((((((p136_1).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).take 5).take 2).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_0_correct]
  exact leaf368

end LangtonsAnt.RankPorts.ChartWork
