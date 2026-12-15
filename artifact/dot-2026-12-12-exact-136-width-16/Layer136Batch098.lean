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

private theorem leaf685 : (((cache_2_1_0_9_0).drop 48).drop 24).good := (b 12 (b 6 l l) (b 6 l l))

theorem Exact136SmallJob685 : ((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).drop 24).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  exact leaf685

private theorem leaf687 : ((cache_2_1_0_9_2).take 29).good := (b 14 (b 7 l l) (b 7 l (b 4 l (b 2 l l))))

theorem Exact136SmallJob687 : (((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 29).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_2_correct]
  exact leaf687

private theorem leaf688 : (((cache_2_1_0_9_2).drop 29).take 14).good := (b 7 l (b 3 l (b 2 (b 1 l (d (b 21 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l))))) l)))

theorem Exact136SmallJob688 : ((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 29).take 14).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_2_correct]
  exact leaf688

private theorem leaf689 : ((((cache_2_1_0_9_2).drop 29).drop 14).take 7).good := (b 3 (b 1 (d (b 12 (b 6 l l) (b 6 l l))) (b 1 l (d (b 8 l l)))) l)

theorem Exact136SmallJob689 : (((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 29).drop 14).take 7).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_2_correct]
  exact leaf689

end LangtonsAnt.RankPorts.ChartWork
