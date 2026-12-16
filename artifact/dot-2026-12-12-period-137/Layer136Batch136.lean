import CacheLayer136d7

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf456 : ((((cache_1_1_1_1_23_4_0).drop 226).drop 113).take 57).good := (b 28 (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) l)) (b 14 (b 7 l (b 3 l l)) (b 7 (b 3 l l) (b 4 l l))))

theorem Exact136SmallJob456 : (((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).drop 226).drop 113).take 57).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_4_correct]
  rw [cache_1_1_1_1_23_4_0_correct]
  exact leaf456

private theorem leaf457 : (((((cache_1_1_1_1_23_4_0).drop 226).drop 113).drop 57).take 28).good := (b 14 (b 7 l l) (b 7 l l))

theorem Exact136SmallJob457 : ((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).drop 226).drop 113).drop 57).take 28).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_4_correct]
  rw [cache_1_1_1_1_23_4_0_correct]
  exact leaf457

private theorem leaf458 : ((((((cache_1_1_1_1_23_4_0).drop 226).drop 113).drop 57).drop 28).take 14).good := (b 7 l l)

theorem Exact136SmallJob458 : (((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).drop 226).drop 113).drop 57).drop 28).take 14).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_4_correct]
  rw [cache_1_1_1_1_23_4_0_correct]
  exact leaf458

end LangtonsAnt.RankPorts.ChartWork
