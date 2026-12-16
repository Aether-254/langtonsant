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

private theorem leaf067 : ((((cache_0_1_0_4_0).take 169).drop 84).take 42).good := (b 21 (b 10 (b 5 l l) (b 5 l (b 3 l l))) (b 10 (b 5 l l) (b 5 l l)))

theorem Exact136SmallJob067 : (((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 169).drop 84).take 42).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_4_correct]
  rw [cache_0_1_0_4_0_correct]
  exact leaf067

private theorem leaf068 : ((((cache_0_1_0_4_0).take 169).drop 84).drop 42).good := (b 21 (b 10 (b 5 l l) (b 5 l (b 3 l l))) (b 11 (b 5 l (b 3 l l)) (b 5 l (b 3 l l))))

theorem Exact136SmallJob068 : (((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 169).drop 84).drop 42).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_4_correct]
  rw [cache_0_1_0_4_0_correct]
  exact leaf068

end LangtonsAnt.RankPorts.ChartWork
