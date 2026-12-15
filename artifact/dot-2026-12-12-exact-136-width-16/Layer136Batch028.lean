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

private theorem leaf634 : ((((cache_2_0).take 8).drop 4).drop 2).good := (b 1 (d (b 4 (b 2 (b 1 l (d (b 16 (b 8 l (b 4 l l)) (b 8 (b 4 l l) l)))) (b 1 l (d (b 8 (b 4 l l) l)))) (b 2 (b 1 l l) (b 1 l (d (b 8 l l)))))) l)

theorem Exact136SmallJob634 : ((((((p136_2).take 1).step).take 8).drop 4).drop 2).good := by
  rw [cache_2_0_correct]
  exact leaf634

private theorem leaf635 : ((((cache_2_0).drop 8).take 4).take 2).good := (b 1 l (d (b 4 (b 2 (b 1 l (d (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 l l)))) (b 1 l l)) (b 2 (b 1 l (d (b 8 l l))) (b 1 l (d (b 8 (b 4 l l) l)))))))

theorem Exact136SmallJob635 : ((((((p136_2).take 1).step).drop 8).take 4).take 2).good := by
  rw [cache_2_0_correct]
  exact leaf635

end LangtonsAnt.RankPorts.ChartWork
