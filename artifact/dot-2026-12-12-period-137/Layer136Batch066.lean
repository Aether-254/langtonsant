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

private theorem leaf378 : ((((cache_1_1_1_0).drop 19).drop 9).drop 5).good := (b 2 (b 1 l (d (b 9 (b 4 l (b 2 l (b 1 l (b 1 l l)))) (b 4 l l)))) (b 1 (d (b 6 l (b 3 l (b 1 l (b 1 l (d (b 14 (b 7 l (b 3 l (b 2 l l))) (b 7 l (b 3 l l))))))))) l))

theorem Exact136SmallJob378 : (((((((((((p136_1).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).drop 5).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_0_correct]
  exact leaf378

private theorem leaf379 : ((((cache_1_1_1_1).take 12).take 6).take 3).good := (b 1 l (b 1 (d (b 4 l l)) (d (b 11 (b 5 l l) (b 5 l l)))))

theorem Exact136SmallJob379 : (((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).take 3).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  exact leaf379

private theorem leaf382 : (((((cache_1_1_1_1).take 12).take 6).drop 3).drop 1).good := (b 1 l (d (b 4 l l)))

theorem Exact136SmallJob382 : ((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).drop 3).drop 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  exact leaf382

private theorem leaf383 : (((((cache_1_1_1_1).take 12).drop 6).take 3).take 1).good := (d (b 9 (b 4 l l) l))

theorem Exact136SmallJob383 : ((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).take 3).take 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  exact leaf383

end LangtonsAnt.RankPorts.ChartWork
