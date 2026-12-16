import CacheLayer136d8

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf266 : (((cache_0_1_0_9_0_194_14_11).drop 2).drop 1).good := l

theorem Exact136SmallJob266 : (((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).drop 1).step).drop 6).drop 3).drop 1).drop 1).step).drop 2).drop 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_14_correct]
  rw [cache_0_1_0_9_0_194_14_11_correct]
  exact leaf266

private theorem leaf413 : ((cache_1_1_1_1_11_9_2_149).take 52).good := (b 26 (b 13 (b 6 l (b 3 l l)) (b 6 l (b 3 l l))) (b 13 (b 6 l l) (b 6 l (b 3 l l))))

theorem Exact136SmallJob413 : (((((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).drop 88).drop 44).take 22).drop 11).drop 5).take 3).drop 1).take 1).step).take 52).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_2_correct]
  rw [cache_1_1_1_1_11_9_2_149_correct]
  exact leaf413

private theorem leaf414 : ((cache_1_1_1_1_11_9_2_149).drop 52).good := (b 26 (b 13 (b 6 l l) (b 6 l l)) (b 13 (b 6 l (b 3 l l)) (b 6 l (b 3 (b 1 l (b 1 l (d (b 2 l l)))) (b 2 l (b 1 l (d l)))))))

theorem Exact136SmallJob414 : (((((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).drop 88).drop 44).take 22).drop 11).drop 5).take 3).drop 1).take 1).step).drop 52).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_2_correct]
  rw [cache_1_1_1_1_11_9_2_149_correct]
  exact leaf414

private theorem leaf420 : (((((cache_1_1_1_1_11_9_2_158).take 24).take 12).take 6).take 3).good := (b 1 l (b 1 (d (b 5 (b 2 l l) (b 2 l l))) l))

theorem Exact136SmallJob420 : ((((((((((((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).drop 88).drop 44).drop 22).take 11).take 5).drop 2).drop 1).drop 1).step).take 24).take 12).take 6).take 3).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_2_correct]
  rw [cache_1_1_1_1_11_9_2_158_correct]
  exact leaf420

end LangtonsAnt.RankPorts.ChartWork
