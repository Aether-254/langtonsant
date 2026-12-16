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

private theorem leaf031 : (((((cache_0_0_5).drop 5).drop 2).drop 1).take 1).good := (d l)

theorem Exact136SmallJob031 : ((((((((((((p136_0).take 1).step).take 8).drop 4).take 2).drop 1).step).drop 5).drop 2).drop 1).take 1).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_5_correct]
  exact leaf031

private theorem leaf037 : (((cache_0_0_6).take 4).take 2).good := (b 1 l (d (b 34 (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))) (b 17 (b 8 l (b 4 l l)) (b 8 (b 4 l l) l)))))

theorem Exact136SmallJob037 : ((((((((((p136_0).take 1).step).take 8).drop 4).drop 2).take 1).step).take 4).take 2).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_6_correct]
  exact leaf037

private theorem leaf038 : (((cache_0_0_6).take 4).drop 2).good := (b 1 l (d (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) l))))

theorem Exact136SmallJob038 : ((((((((((p136_0).take 1).step).take 8).drop 4).drop 2).take 1).step).take 4).drop 2).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_6_correct]
  exact leaf038

end LangtonsAnt.RankPorts.ChartWork
