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

private theorem leaf159 : ((cache_0_1_0_9_0_194_11_62_17_5).drop 60).good := (b 30 (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l))) (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l))))

theorem Exact136SmallJob159 : (((((((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 12).take 6).drop 3).drop 1).drop 1).step).drop 5).take 2).take 1).step).drop 60).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_62_correct]
  rw [cache_0_1_0_9_0_194_11_62_17_correct]
  rw [cache_0_1_0_9_0_194_11_62_17_5_correct]
  exact leaf159

private theorem leaf161 : ((cache_0_1_0_9_0_194_11_62_17_7).take 50).good := (b 25 (b 12 (b 6 l l) (b 6 l (b 3 l l))) (b 12 (b 6 l l) (b 6 l (b 3 l l))))

theorem Exact136SmallJob161 : (((((((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 12).take 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).take 1).step).take 50).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_62_correct]
  rw [cache_0_1_0_9_0_194_11_62_17_correct]
  rw [cache_0_1_0_9_0_194_11_62_17_7_correct]
  exact leaf161

end LangtonsAnt.RankPorts.ChartWork
