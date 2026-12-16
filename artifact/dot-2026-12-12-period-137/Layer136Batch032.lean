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

private theorem leaf007 : ((((((((cache_0_0_1).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).take 1).good := (d l)

theorem Exact136SmallJob007 : (((((((((((((((p136_0).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).take 1).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_1_correct]
  exact leaf007

private theorem leaf013 : ((cache_0_0_2).take 38).good := (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 9 (b 4 l l) (b 5 l l)))

theorem Exact136SmallJob013 : (((((((((p136_0).take 1).step).take 8).take 4).drop 2).take 1).step).take 38).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_2_correct]
  exact leaf013

private theorem leaf014 : (((cache_0_0_2).drop 38).take 19).good := (b 9 (b 4 l (b 2 (b 1 (d (b 8 (b 4 l l) (b 4 l l))) (d (b 4 l l))) l)) (b 5 l (b 2 (b 1 (d (b 9 (b 4 l l) (b 4 l l))) l) (b 1 l (b 1 l l)))))

theorem Exact136SmallJob014 : ((((((((((p136_0).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).take 19).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_2_correct]
  exact leaf014

end LangtonsAnt.RankPorts.ChartWork
