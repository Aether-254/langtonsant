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

private theorem leaf400 : (((cache_1_1_1_1_11_9_0).take 118).drop 59).good := (b 29 (b 14 (b 7 l (b 3 l l)) (b 7 l l)) (b 15 (b 7 l l) (b 7 l l)))

theorem Exact136SmallJob400 : (((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).take 2).take 1).step).take 118).drop 59).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_0_correct]
  exact leaf400

private theorem leaf401 : (((((cache_1_1_1_1_11_9_0).drop 118).take 59).take 29).take 14).good := (b 7 (b 3 l (b 2 l (b 1 (d (b 9 (b 4 l l) (b 4 l l))) (d (b 12 (b 6 l l) (b 6 l l)))))) l)

theorem Exact136SmallJob401 : (((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).take 2).take 1).step).drop 118).take 59).take 29).take 14).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_0_correct]
  exact leaf401

private theorem leaf402 : (((((cache_1_1_1_1_11_9_0).drop 118).take 59).take 29).drop 14).good := (b 7 (b 3 (b 1 l (b 1 (d (b 7 (b 3 l l) (b 4 l l))) (d l))) l) l)

theorem Exact136SmallJob402 : (((((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).take 2).take 1).step).drop 118).take 59).take 29).drop 14).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_11_correct]
  rw [cache_1_1_1_1_11_9_correct]
  rw [cache_1_1_1_1_11_9_0_correct]
  exact leaf402

end LangtonsAnt.RankPorts.ChartWork
