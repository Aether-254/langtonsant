import CacheLayer136d5

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf389 : (((cache_1_1_1_1_11).take 5).take 2).good := (b 1 (d (b 14 (b 7 l (b 3 l l)) (b 7 l (b 4 (b 2 (b 1 (d (b 13 (b 6 l l) (b 7 l l))) l) l) l)))) l)

theorem Exact136SmallJob389 : ((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).take 5).take 2).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  exact leaf389

private theorem leaf392 : ((((cache_1_1_1_1_11).take 5).drop 2).drop 1).good := l

theorem Exact136SmallJob392 : (((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).take 5).drop 2).drop 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  exact leaf392

private theorem leaf393 : (((cache_1_1_1_1_11).drop 5).take 2).good := l

theorem Exact136SmallJob393 : ((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).take 2).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  exact leaf393

private theorem leaf394 : ((((cache_1_1_1_1_11).drop 5).drop 2).take 1).good := l

theorem Exact136SmallJob394 : (((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).take 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  exact leaf394

end LangtonsAnt.RankPorts.ChartWork
