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

private theorem leaf264 : (((cache_0_1_0_9_0_194_14_11_2).take 6).drop 3).good := l

theorem Exact136SmallJob264 : ((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).drop 1).step).drop 6).drop 3).drop 1).drop 1).step).drop 2).take 1).step).take 6).drop 3).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_14_correct]
  rw [cache_0_1_0_9_0_194_14_11_correct]
  rw [cache_0_1_0_9_0_194_14_11_2_correct]
  exact leaf264

private theorem leaf265 : ((cache_0_1_0_9_0_194_14_11_2).drop 6).good := (b 3 l l)

theorem Exact136SmallJob265 : (((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).drop 1).step).drop 6).drop 3).drop 1).drop 1).step).drop 2).take 1).step).drop 6).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_14_correct]
  rw [cache_0_1_0_9_0_194_14_11_correct]
  rw [cache_0_1_0_9_0_194_14_11_2_correct]
  exact leaf265

private theorem leaf422 : ((cache_1_1_1_1_11_9_2_158_4).take 22).good := (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 5 (b 2 l l) (b 3 l l)))

theorem Exact136SmallJob422 : ((((((((((((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).drop 88).drop 44).drop 22).take 11).take 5).drop 2).drop 1).drop 1).step).take 24).take 12).take 6).drop 3).drop 1).take 1).step).take 22).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_2_correct]
  rw [cache_1_1_1_1_11_9_2_158_correct]
  rw [cache_1_1_1_1_11_9_2_158_4_correct]
  exact leaf422

private theorem leaf423 : ((cache_1_1_1_1_11_9_2_158_4).drop 22).good := (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))

theorem Exact136SmallJob423 : ((((((((((((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).drop 88).drop 44).drop 22).take 11).take 5).drop 2).drop 1).drop 1).step).take 24).take 12).take 6).drop 3).drop 1).take 1).step).drop 22).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_2_correct]
  rw [cache_1_1_1_1_11_9_2_158_correct]
  rw [cache_1_1_1_1_11_9_2_158_4_correct]
  exact leaf423

end LangtonsAnt.RankPorts.ChartWork
