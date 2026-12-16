import CacheLayer136d4

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf375 : ((((((cache_1_1_1_0).take 19).drop 9).drop 5).drop 2).drop 1).good := (b 1 (d (b 10 (b 5 (b 2 l l) (b 2 (b 1 l (d (b 5 l l))) l)) (b 5 l (b 2 (b 1 l (d (b 5 l l))) (b 1 l (b 1 l (d l))))))) l)

theorem Exact136SmallJob375 : (((((((((((((p136_1).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).drop 5).drop 2).drop 1).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_0_correct]
  exact leaf375

private theorem leaf376 : (((cache_1_1_1_0).drop 19).take 9).good := (b 4 l (b 2 l (b 1 l (b 1 (d l) (d (b 10 (b 5 l l) (b 5 l l)))))))

theorem Exact136SmallJob376 : ((((((((((p136_1).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).take 9).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_0_correct]
  exact leaf376

private theorem leaf377 : ((((cache_1_1_1_0).drop 19).drop 9).take 5).good := (b 2 l (b 1 l (b 1 (d (b 6 l l)) (d (b 5 l l)))))

theorem Exact136SmallJob377 : (((((((((((p136_1).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).take 5).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_0_correct]
  exact leaf377

end LangtonsAnt.RankPorts.ChartWork
