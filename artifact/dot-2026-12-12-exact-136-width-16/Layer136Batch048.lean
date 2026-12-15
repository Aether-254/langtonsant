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

private theorem leaf626 : (((((cache_2_0_1).drop 38).drop 19).drop 10).take 5).good := (b 2 (b 1 l l) l)

theorem Exact136SmallJob626 : ((((((((((((p136_2).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).take 5).good := by
  rw [cache_2_0_correct]
  rw [cache_2_0_1_correct]
  exact leaf626

private theorem leaf627 : (((((cache_2_0_1).drop 38).drop 19).drop 10).drop 5).good := (b 2 l (b 1 l (b 1 l (d (b 2 (b 1 l l) (b 1 (d (b 7 l (b 4 l l))) (b 1 (d (b 17 (b 8 l (b 4 l l)) (b 9 (b 4 l l) l))) l)))))))

theorem Exact136SmallJob627 : ((((((((((((p136_2).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).good := by
  rw [cache_2_0_correct]
  rw [cache_2_0_1_correct]
  exact leaf627

private theorem leaf628 : ((cache_2_0_2).take 38).good := (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 9 (b 4 l l) (b 5 l l)))

theorem Exact136SmallJob628 : (((((((((p136_2).take 1).step).take 8).take 4).drop 2).take 1).step).take 38).good := by
  rw [cache_2_0_correct]
  rw [cache_2_0_2_correct]
  exact leaf628

private theorem leaf629 : (((cache_2_0_2).drop 38).take 19).good := (b 9 (b 4 l l) (b 5 l l))

theorem Exact136SmallJob629 : ((((((((((p136_2).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).take 19).good := by
  rw [cache_2_0_correct]
  rw [cache_2_0_2_correct]
  exact leaf629

end LangtonsAnt.RankPorts.ChartWork
