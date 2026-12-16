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

private theorem leaf091 : (((((cache_0_1_0_9_0).take 109).drop 54).drop 27).drop 14).good := (b 7 (b 3 (b 1 l (b 1 l (d (b 7 l (b 4 l l))))) l) (b 3 l (b 2 l (b 1 (d (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l)))) l))))

theorem Exact136SmallJob091 : ((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 109).drop 54).drop 27).drop 14).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  exact leaf091

private theorem leaf092 : ((((((cache_0_1_0_9_0).drop 109).take 55).take 27).take 13).take 6).good := (b 3 l (b 1 l l))

theorem Exact136SmallJob092 : (((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).take 55).take 27).take 13).take 6).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  exact leaf092

private theorem leaf093 : (((((((cache_0_1_0_9_0).drop 109).take 55).take 27).take 13).drop 6).take 3).good := l

theorem Exact136SmallJob093 : ((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).take 55).take 27).take 13).drop 6).take 3).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  exact leaf093

private theorem leaf094 : (((((((((cache_0_1_0_9_0).drop 109).take 55).take 27).take 13).drop 6).drop 3).take 2).take 1).good := l

theorem Exact136SmallJob094 : ((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).take 55).take 27).take 13).drop 6).drop 3).take 2).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  exact leaf094

end LangtonsAnt.RankPorts.ChartWork
