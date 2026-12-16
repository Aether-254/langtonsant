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

private theorem leaf077 : ((((cache_0_1_0).drop 5).take 2).take 1).good := (d (b 6 (b 3 l l) l))

theorem Exact136SmallJob077 : (((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).take 2).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  exact leaf077

private theorem leaf080 : ((((cache_0_1_0).drop 5).drop 2).take 1).good := l

theorem Exact136SmallJob080 : (((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  exact leaf080

private theorem leaf332 : (((cache_1_0_3).take 84).take 42).good := (b 21 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l)))

theorem Exact136SmallJob332 : ((((((((((p136_1).take 1).step).take 8).take 4).drop 2).drop 1).step).take 84).take 42).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_3_correct]
  exact leaf332

private theorem leaf333 : (((cache_1_0_3).take 84).drop 42).good := (b 21 (b 10 (b 5 l (b 2 l l)) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l)))

theorem Exact136SmallJob333 : ((((((((((p136_1).take 1).step).take 8).take 4).drop 2).drop 1).step).take 84).drop 42).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_3_correct]
  exact leaf333

end LangtonsAnt.RankPorts.ChartWork
