import CacheLayer136d3

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

private theorem leaf015 : ((((cache_0_0_2).drop 38).drop 19).take 10).good := (b 5 (b 2 l (b 1 l (b 1 l (d (b 6 l l))))) (b 2 (b 1 (d (b 9 (b 4 l l) (b 4 l l))) l) (b 1 l (b 1 (d l) l))))

theorem Exact136SmallJob015 : (((((((((((p136_0).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).take 10).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_2_correct]
  exact leaf015

private theorem leaf016 : (((((cache_0_0_2).drop 38).drop 19).drop 10).take 5).good := (b 2 l (b 1 l (b 1 l l)))

theorem Exact136SmallJob016 : ((((((((((((p136_0).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).take 5).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_2_correct]
  exact leaf016

private theorem leaf017 : ((((((cache_0_0_2).drop 38).drop 19).drop 10).drop 5).take 2).good := (b 1 l (d (b 9 (b 4 l l) (b 4 l l))))

theorem Exact136SmallJob017 : (((((((((((((p136_0).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).drop 5).take 2).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_2_correct]
  exact leaf017

private theorem leaf018 : (((((((cache_0_0_2).drop 38).drop 19).drop 10).drop 5).drop 2).take 1).good := (d (b 3 l (b 2 (b 1 (d (b 4 l l)) l) l)))

theorem Exact136SmallJob018 : ((((((((((((((p136_0).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).take 1).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_2_correct]
  exact leaf018

end LangtonsAnt.RankPorts.ChartWork
