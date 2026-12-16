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

private theorem leaf171 : (((((cache_0_1_0_9_0_194_11_62_22_0).take 272).drop 136).take 68).drop 34).good := (b 17 (b 8 (b 4 l l) (b 4 l (b 2 l l))) (b 8 (b 4 l l) (b 4 l (b 2 l l))))

theorem Exact136SmallJob171 : (((((((((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 12).drop 6).drop 3).drop 1).take 1).step).take 2).take 1).step).take 272).drop 136).take 68).drop 34).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_62_correct]
  rw [cache_0_1_0_9_0_194_11_62_22_correct]
  rw [cache_0_1_0_9_0_194_11_62_22_0_correct]
  exact leaf171

private theorem leaf172 : (((((cache_0_1_0_9_0_194_11_62_22_0).take 272).drop 136).drop 68).take 34).good := (b 17 (b 8 (b 4 l l) (b 4 l (b 2 l l))) (b 8 (b 4 l l) (b 4 l l)))

theorem Exact136SmallJob172 : (((((((((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 12).drop 6).drop 3).drop 1).take 1).step).take 2).take 1).step).take 272).drop 136).drop 68).take 34).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_62_correct]
  rw [cache_0_1_0_9_0_194_11_62_22_correct]
  rw [cache_0_1_0_9_0_194_11_62_22_0_correct]
  exact leaf172

private theorem leaf173 : (((((cache_0_1_0_9_0_194_11_62_22_0).take 272).drop 136).drop 68).drop 34).good := (b 17 (b 8 (b 4 l l) (b 4 l (b 2 l l))) (b 8 (b 4 l l) (b 4 l l)))

theorem Exact136SmallJob173 : (((((((((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 12).drop 6).drop 3).drop 1).take 1).step).take 2).take 1).step).take 272).drop 136).drop 68).drop 34).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_62_correct]
  rw [cache_0_1_0_9_0_194_11_62_22_correct]
  rw [cache_0_1_0_9_0_194_11_62_22_0_correct]
  exact leaf173

end LangtonsAnt.RankPorts.ChartWork
