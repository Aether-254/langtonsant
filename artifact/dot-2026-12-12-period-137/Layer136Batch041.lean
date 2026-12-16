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

private theorem leaf336 : (((((cache_1_0_3).drop 84).drop 42).drop 21).take 11).good := (b 5 (b 2 l (b 1 l (b 1 (d (b 12 (b 6 l l) (b 6 l l))) l))) (b 3 (b 1 l l) l))

theorem Exact136SmallJob336 : ((((((((((((p136_1).take 1).step).take 8).take 4).drop 2).drop 1).step).drop 84).drop 42).drop 21).take 11).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_3_correct]
  exact leaf336

private theorem leaf337 : (((((cache_1_0_3).drop 84).drop 42).drop 21).drop 11).good := (b 5 (b 2 l (b 1 l (b 1 l l))) (b 3 (b 1 l l) (b 1 l (b 1 l (d (b 2 (b 1 (d (b 6 l l)) l) l))))))

theorem Exact136SmallJob337 : ((((((((((((p136_1).take 1).step).take 8).take 4).drop 2).drop 1).step).drop 84).drop 42).drop 21).drop 11).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_3_correct]
  exact leaf337

private theorem leaf340 : (((cache_1_0_7).take 14).take 7).good := (b 3 (b 1 l (b 1 (d (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l)))) l)) (b 2 (b 1 (d (b 4 l l)) (d (b 3 l l))) (b 1 (d (b 6 (b 3 l l) l)) l)))

theorem Exact136SmallJob340 : ((((((((((p136_1).take 1).step).take 8).drop 4).drop 2).drop 1).step).take 14).take 7).good := by
  rw [cache_1_0_correct]
  rw [cache_1_0_7_correct]
  exact leaf340

end LangtonsAnt.RankPorts.ChartWork
