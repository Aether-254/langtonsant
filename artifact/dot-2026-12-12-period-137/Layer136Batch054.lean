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

private theorem leaf032 : (((cache_0_0_5_9).take 6).take 3).good := l

theorem Exact136SmallJob032 : (((((((((((((((p136_0).take 1).step).take 8).drop 4).take 2).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 6).take 3).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_5_correct]
  rw [cache_0_0_5_9_correct]
  exact leaf032

private theorem leaf035 : ((((cache_0_0_5_9).take 6).drop 3).drop 1).good := (b 1 l (d (b 21 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) l))))

theorem Exact136SmallJob035 : ((((((((((((((((p136_0).take 1).step).take 8).drop 4).take 2).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 6).drop 3).drop 1).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_5_correct]
  rw [cache_0_0_5_9_correct]
  exact leaf035

private theorem leaf036 : ((cache_0_0_5_9).drop 6).good := (b 3 l (b 1 (d (b 15 (b 7 l (b 4 l l)) (b 7 l (b 4 l l)))) (b 1 l (d (b 24 (b 12 (b 6 l l) (b 6 l (b 3 l l))) (b 12 (b 6 l l) (b 6 l l)))))))

theorem Exact136SmallJob036 : ((((((((((((((p136_0).take 1).step).take 8).drop 4).take 2).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 6).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_5_correct]
  rw [cache_0_0_5_9_correct]
  exact leaf036

private theorem leaf049 : (((cache_0_0_10_9).take 6).take 3).good := l

theorem Exact136SmallJob049 : (((((((((((((((p136_0).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 6).take 3).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_10_correct]
  rw [cache_0_0_10_9_correct]
  exact leaf049

end LangtonsAnt.RankPorts.ChartWork
