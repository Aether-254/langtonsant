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

private theorem leaf643 : ((cache_2_1_0_4).take 2).good := (b 1 (d (b 11 (b 5 l l) (b 5 l l))) (d (b 10 (b 5 l l) (b 5 l l))))

theorem Exact136SmallJob643 : ((((((((((((p136_2).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).take 2).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_4_correct]
  exact leaf643

private theorem leaf644 : (((cache_2_1_0_4).drop 2).take 1).good := (d (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l))))

theorem Exact136SmallJob644 : (((((((((((((p136_2).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).drop 2).take 1).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_4_correct]
  exact leaf644

private theorem leaf645 : (((cache_2_1_0_4).drop 2).drop 1).good := (d (b 26 (b 13 (b 6 l l) (b 6 l l)) (b 13 (b 6 l l) (b 7 l l))))

theorem Exact136SmallJob645 : (((((((((((((p136_2).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_4_correct]
  exact leaf645

private theorem leaf686 : (((cache_2_1_0_9).take 2).drop 1).good := (d (b 6 l l))

theorem Exact136SmallJob686 : (((((((((((((p136_2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).drop 1).good := by
  rw [cache_2_1_correct]
  rw [cache_2_1_0_correct]
  rw [cache_2_1_0_9_correct]
  exact leaf686

end LangtonsAnt.RankPorts.ChartWork
