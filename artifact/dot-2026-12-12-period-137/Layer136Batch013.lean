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

private theorem leaf190 : ((((cache_0_1_0_9_0_194_11_62_23_2).take 170).take 85).drop 42).good := (b 21 (b 10 (b 5 l l) (b 5 l l)) (b 11 (b 5 l l) (b 5 (b 2 (b 1 l l) l) l)))

theorem Exact136SmallJob190 : ((((((((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 2).take 1).step).take 170).take 85).drop 42).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_62_correct]
  rw [cache_0_1_0_9_0_194_11_62_23_correct]
  rw [cache_0_1_0_9_0_194_11_62_23_2_correct]
  exact leaf190

private theorem leaf191 : ((((cache_0_1_0_9_0_194_11_62_23_2).take 170).drop 85).take 42).good := (b 21 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l)))

theorem Exact136SmallJob191 : ((((((((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 2).take 1).step).take 170).drop 85).take 42).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_62_correct]
  rw [cache_0_1_0_9_0_194_11_62_23_correct]
  rw [cache_0_1_0_9_0_194_11_62_23_2_correct]
  exact leaf191

private theorem leaf192 : ((((cache_0_1_0_9_0_194_11_62_23_2).take 170).drop 85).drop 42).good := (b 21 (b 10 (b 5 l l) (b 5 l l)) (b 11 (b 5 (b 2 (b 1 l (d (b 3 l l))) (b 1 (d l) l)) l) (b 5 l l)))

theorem Exact136SmallJob192 : ((((((((((((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 2).take 1).step).take 170).drop 85).drop 42).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_62_correct]
  rw [cache_0_1_0_9_0_194_11_62_23_correct]
  rw [cache_0_1_0_9_0_194_11_62_23_2_correct]
  exact leaf192

end LangtonsAnt.RankPorts.ChartWork
