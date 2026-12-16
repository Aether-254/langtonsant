import CacheLayer136d10

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf195 : (((cache_0_1_0_9_0_194_11_62_23_2).drop 170).drop 85).good := (b 43 (b 21 (b 10 (b 5 l l) (b 5 l l)) (b 11 (b 5 l l) (b 5 l l))) (b 21 (b 10 (b 5 l l) (b 5 l l)) (b 11 (b 5 l l) l)))

theorem Exact136SmallJob195 : (((((((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 2).take 1).step).drop 170).drop 85).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_62_correct]
  rw [cache_0_1_0_9_0_194_11_62_23_correct]
  rw [cache_0_1_0_9_0_194_11_62_23_2_correct]
  exact leaf195

private theorem leaf205 : ((cache_0_1_0_9_0_194_12_30_1_0).take 32).good := (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l)))

theorem Exact136SmallJob205 : ((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 16).drop 8).drop 4).drop 2).take 1).step).take 2).drop 1).step).take 1).step).take 32).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_12_correct]
  rw [cache_0_1_0_9_0_194_12_30_correct]
  rw [cache_0_1_0_9_0_194_12_30_1_correct]
  rw [cache_0_1_0_9_0_194_12_30_1_0_correct]
  exact leaf205

end LangtonsAnt.RankPorts.ChartWork
