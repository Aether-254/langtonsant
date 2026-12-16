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

private theorem leaf061 : (((cache_0_1_0_1).drop 72).take 36).good := (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l)))

theorem Exact136SmallJob061 : ((((((((((((p136_0).drop 1).step).take 2).take 1).step).take 5).take 2).drop 1).step).drop 72).take 36).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_1_correct]
  exact leaf061

private theorem leaf062 : (((cache_0_1_0_1).drop 72).drop 36).good := (b 18 (b 9 (b 4 l (b 2 l l)) (b 4 (b 2 l l) l)) (b 9 (b 4 l (b 2 l l)) l))

theorem Exact136SmallJob062 : ((((((((((((p136_0).drop 1).step).take 2).take 1).step).take 5).take 2).drop 1).step).drop 72).drop 36).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_1_correct]
  exact leaf062

private theorem leaf073 : (((cache_0_1_0_4).take 2).drop 1).good := (d (b 14 (b 7 (b 3 l l) l) (b 7 l (b 4 l l))))

theorem Exact136SmallJob073 : (((((((((((((p136_0).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).take 2).drop 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_4_correct]
  exact leaf073

end LangtonsAnt.RankPorts.ChartWork
