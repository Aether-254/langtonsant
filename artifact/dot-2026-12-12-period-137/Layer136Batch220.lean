import CacheLayer136d9

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf145 : (((((cache_0_1_0_9_0_194_11_62_16).drop 10).take 5).drop 2).take 1).good := (d (b 38 (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 9 (b 4 l l) (b 5 l l))) (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l)))))

theorem Exact136SmallJob145 : ((((((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 12).take 6).drop 3).drop 1).take 1).step).drop 10).take 5).drop 2).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_62_correct]
  rw [cache_0_1_0_9_0_194_11_62_16_correct]
  exact leaf145

private theorem leaf146 : (((((cache_0_1_0_9_0_194_11_62_16).drop 10).take 5).drop 2).drop 1).good := (b 1 (d (b 4 (b 2 l l) (b 2 l l))) l)

theorem Exact136SmallJob146 : ((((((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 12).take 6).drop 3).drop 1).take 1).step).drop 10).take 5).drop 2).drop 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_62_correct]
  rw [cache_0_1_0_9_0_194_11_62_16_correct]
  exact leaf146

private theorem leaf147 : (((cache_0_1_0_9_0_194_11_62_16).drop 10).drop 5).good := (b 2 (b 1 l l) (b 1 l (b 1 l (d (b 6 l (b 3 l l))))))

theorem Exact136SmallJob147 : ((((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 12).take 6).drop 3).drop 1).take 1).step).drop 10).drop 5).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_62_correct]
  rw [cache_0_1_0_9_0_194_11_62_16_correct]
  exact leaf147

private theorem leaf154 : ((((cache_0_1_0_9_0_194_11_62_17).take 5).drop 2).take 1).good := (d (b 5 l l))

theorem Exact136SmallJob154 : (((((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 12).take 6).drop 3).drop 1).drop 1).step).take 5).drop 2).take 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_62_correct]
  rw [cache_0_1_0_9_0_194_11_62_17_correct]
  exact leaf154

end LangtonsAnt.RankPorts.ChartWork
