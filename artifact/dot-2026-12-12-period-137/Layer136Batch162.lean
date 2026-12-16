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

private theorem leaf111 : (((((cache_0_1_0_9_0_178_1_10).drop 7).drop 3).drop 2).drop 1).good := (d (b 1 (d (b 12 (b 6 l l) (b 6 l l))) l))

theorem Exact136SmallJob111 : (((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).take 27).drop 13).take 7).take 3).drop 1).take 1).step).take 2).drop 1).step).drop 6).drop 3).drop 1).take 1).step).drop 7).drop 3).drop 2).drop 1).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_178_correct]
  rw [cache_0_1_0_9_0_178_1_correct]
  rw [cache_0_1_0_9_0_178_1_10_correct]
  exact leaf111

private theorem leaf126 : ((cache_0_1_0_9_0_194_11_57).take 8).good := (b 4 l (b 2 l (b 1 l (d (b 4 l (b 2 l l))))))

theorem Exact136SmallJob126 : ((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).take 4).drop 2).drop 1).step).take 8).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_57_correct]
  exact leaf126

private theorem leaf127 : (((cache_0_1_0_9_0_194_11_57).drop 8).take 4).good := (b 2 (b 1 (d (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l (b 3 l (b 1 l (b 1 l (d (b 3 l l))))))))) l) l)

theorem Exact136SmallJob127 : (((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).take 4).drop 2).drop 1).step).drop 8).take 4).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_57_correct]
  exact leaf127

private theorem leaf128 : ((((cache_0_1_0_9_0_194_11_57).drop 8).drop 4).take 2).good := l

theorem Exact136SmallJob128 : ((((((((((((((((((((((((((((((((((((((p136_0).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).take 4).drop 2).drop 1).step).drop 8).drop 4).take 2).good := by
  rw [cache_0_1_correct]
  rw [cache_0_1_0_correct]
  rw [cache_0_1_0_9_correct]
  rw [cache_0_1_0_9_0_correct]
  rw [cache_0_1_0_9_0_194_correct]
  rw [cache_0_1_0_9_0_194_11_correct]
  rw [cache_0_1_0_9_0_194_11_57_correct]
  exact leaf128

end LangtonsAnt.RankPorts.ChartWork
