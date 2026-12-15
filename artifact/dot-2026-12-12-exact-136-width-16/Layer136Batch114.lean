import CacheLayer136d6

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf657 : (((cache_2_1_0_9_0_71).drop 7).take 4).good := l

theorem Exact136SmallJob657 : ((((((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 7).take 4).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  rw [cache_2_1_0_9_0_71_correct]
  exact leaf657

private theorem leaf680 : (((((cache_2_1_0_9_0_71).drop 7).drop 4).drop 2).take 1).good := (d (b 3 (b 1 l (b 1 (d (b 21 (b 10 (b 5 l l) (b 5 l l)) (b 11 (b 5 l l) (b 5 l l)))) l)) (b 1 l (b 1 (d (b 13 (b 6 l l) (b 7 l l))) l))))

theorem Exact136SmallJob680 : ((((((((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 7).drop 4).drop 2).take 1).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_0_correct]
  rw [cache_2_1_0_9_0_71_correct]
  exact leaf680

private theorem leaf693 : ((cache_2_1_0_9_2_57).take 2).good := (b 1 (d (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l)))) (d l))

theorem Exact136SmallJob693 : ((((((((((((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 29).drop 14).drop 7).drop 4).drop 2).drop 1).step).take 2).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  rw [cache_2_1_0_9_2_correct]
  rw [cache_2_1_0_9_2_57_correct]
  exact leaf693

end LangtonsAnt.RankPorts.ChartWork
