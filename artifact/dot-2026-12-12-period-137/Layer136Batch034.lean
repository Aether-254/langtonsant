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

private theorem leaf019 : ((((((((cache_0_0_2).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).take 1).good := l

theorem Exact136SmallJob019 : (((((((((((((((p136_0).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).take 1).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_2_correct]
  exact leaf019

private theorem leaf028 : ((cache_0_0_5).take 5).good := (b 2 l (b 1 (d (b 6 l l)) l))

theorem Exact136SmallJob028 : (((((((((p136_0).take 1).step).take 8).drop 4).take 2).drop 1).step).take 5).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_5_correct]
  exact leaf028

private theorem leaf029 : (((cache_0_0_5).drop 5).take 2).good := (b 1 (d (b 27 (b 13 (b 6 l (b 3 l l)) (b 7 l (b 3 l l))) (b 13 (b 6 l l) (b 7 l l)))) l)

theorem Exact136SmallJob029 : ((((((((((p136_0).take 1).step).take 8).drop 4).take 2).drop 1).step).drop 5).take 2).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_5_correct]
  exact leaf029

private theorem leaf030 : ((((cache_0_0_5).drop 5).drop 2).take 1).good := l

theorem Exact136SmallJob030 : (((((((((((p136_0).take 1).step).take 8).drop 4).take 2).drop 1).step).drop 5).drop 2).take 1).good := by
  rw [cache_0_0_correct]
  rw [cache_0_0_5_correct]
  exact leaf030

end LangtonsAnt.RankPorts.ChartWork
