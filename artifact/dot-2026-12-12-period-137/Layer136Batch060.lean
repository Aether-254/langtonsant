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

private theorem leaf084 : ((((((cache_0_1_0_8).drop 12).drop 6).take 3).drop 1).take 1).good := l

theorem Exact136SmallJob084 : ((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).take 1).step).drop 12).drop 6).take 3).drop 1).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_8_correct]
  exact leaf084

private theorem leaf087 : ((((cache_0_1_0_8).drop 12).drop 6).drop 3).good := (b 1 l (b 1 (d (b 5 l (b 2 l (b 1 (d (b 6 l l)) (b 1 l (d (b 6 l l))))))) l))

theorem Exact136SmallJob087 : ((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).take 1).step).drop 12).drop 6).drop 3).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_8_correct]
  exact leaf087

private theorem leaf320 : ((cache_0_1_1_0).take 12).good := (b 6 (b 3 (b 1 l (b 1 (d (b 9 (b 4 l l) (b 4 l l))) (d (b 4 l l)))) (b 1 l (b 1 l (d (b 4 l l))))) (b 3 (b 1 (d (b 4 l l)) l) l))

theorem Exact136SmallJob320 : (((((((((p136_0).drop 1).step).take 2).drop 1).step).take 1).step).take 12).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_1_correct]
  rw [cache_0_1_1_0_correct]
  exact leaf320

private theorem leaf321 : ((cache_0_1_1_0).drop 12).good := (b 6 (b 3 (b 1 l (b 1 l l)) (b 1 l (b 1 l (d (b 11 (b 5 l (b 3 l l)) (b 5 l l)))))) (b 3 (b 1 (d (b 6 l l)) l) l))

theorem Exact136SmallJob321 : (((((((((p136_0).drop 1).step).take 2).drop 1).step).take 1).step).drop 12).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_1_correct]
  rw [cache_0_1_1_0_correct]
  exact leaf321

end LangtonsAnt.RankPorts.ChartWork
