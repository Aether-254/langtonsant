import CacheLayer136d7

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf407 : (((cache_1_1_1_1_11_9_2).take 88).take 44).good := (b 22 (b 11 (b 5 l l) (b 5 l l)) (b 11 (b 5 l l) (b 5 l l)))

theorem Exact136SmallJob407 : (((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).take 88).take 44).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_2_correct]
  exact leaf407

private theorem leaf408 : (((cache_1_1_1_1_11_9_2).take 88).drop 44).good := (b 22 (b 11 (b 5 l l) (b 5 l l)) (b 11 (b 5 l (b 3 l (b 1 l l))) (b 5 l l)))

theorem Exact136SmallJob408 : (((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).take 88).drop 44).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_2_correct]
  exact leaf408

private theorem leaf409 : (((cache_1_1_1_1_11_9_2).drop 88).take 44).good := (b 22 (b 11 (b 5 (b 2 l l) l) (b 5 l l)) (b 11 (b 5 l l) (b 5 l l)))

theorem Exact136SmallJob409 : (((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).drop 88).take 44).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_2_correct]
  exact leaf409

private theorem leaf410 : (((((cache_1_1_1_1_11_9_2).drop 88).drop 44).take 22).take 11).good := (b 5 (b 2 (b 1 l (d l)) l) l)

theorem Exact136SmallJob410 : (((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).drop 88).drop 44).take 22).take 11).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_2_correct]
  exact leaf410

end LangtonsAnt.RankPorts.ChartWork
