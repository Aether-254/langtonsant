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

private theorem leaf076 : ((cache_0_1_0_4_3).drop 51).good := (b 25 (b 12 (b 6 l l) (b 6 l l)) (b 13 (b 6 l l) (b 6 l (b 3 l l))))

theorem Exact136SmallJob076 : (((((((((((((((p136_0).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 51).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_4_correct]
  rw [cache_0_1_0_4_3_correct]
  exact leaf076

private theorem leaf085 : ((cache_0_1_0_8_20).take 6).good := l

theorem Exact136SmallJob085 : ((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).take 1).step).drop 12).drop 6).take 3).drop 1).drop 1).step).take 6).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_8_correct]
  rw [cache_0_1_0_8_20_correct]
  exact leaf085

private theorem leaf086 : ((cache_0_1_0_8_20).drop 6).good := (b 3 l (b 2 (b 1 l (d l)) (b 1 (d (b 32 (b 16 (b 8 l l) (b 8 l l)) (b 16 (b 8 l l) (b 8 l l)))) (d (b 10 (b 5 l l) l)))))

theorem Exact136SmallJob086 : ((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).take 1).step).drop 12).drop 6).take 3).drop 1).drop 1).step).drop 6).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_8_correct]
  rw [cache_0_1_0_8_20_correct]
  exact leaf086

end LangtonsAnt.RankPorts.ChartWork
