import CacheLayer136d5

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf444 : ((cache_1_1_1_1_21).take 7).good := l

theorem Exact136SmallJob444 : ((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).take 1).step).take 7).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_21_correct]
  exact leaf444

private theorem leaf445 : (((cache_1_1_1_1_21).drop 7).take 3).good := (b 1 l (b 1 (d (b 13 (b 6 (b 3 l l) (b 3 (b 1 l (b 1 l (d (b 1 (d (b 4 l l)) l)))) l)) (b 6 l (b 3 l (b 2 (b 1 l (d (b 6 l l))) (b 1 (d (b 3 (b 1 l l) l)) l)))))) l))

theorem Exact136SmallJob445 : (((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).take 1).step).drop 7).take 3).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_21_correct]
  exact leaf445

private theorem leaf446 : (((cache_1_1_1_1_21).drop 7).drop 3).good := (b 2 (b 1 l (d (b 6 l (b 3 l (b 2 l (b 1 l (d l))))))) (b 1 (d (b 2 l (b 1 (d l) l))) l))

theorem Exact136SmallJob446 : (((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).take 1).step).drop 7).drop 3).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_21_correct]
  exact leaf446

private theorem leaf448 : ((cache_1_1_1_1_23).take 3).good := (b 1 (d (b 7 (b 3 l l) (b 4 l l))) l)

theorem Exact136SmallJob448 : (((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).take 3).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  exact leaf448

end LangtonsAnt.RankPorts.ChartWork
