import One28Roots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem One28Job094 : ((((((((((((((((((((((((((((((u128_0).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).take 1).step).take 53).drop 26).take 13).drop 6).drop 3).drop 2).drop 1).step).take 12).good :=
  (b 6 (b 3 (b 1 l (b 1 l l)) (b 1 l (b 1 l l))) (b 3 (b 1 l (b 1 l l)) (b 1 l (b 1 l l))))

end LangtonsAnt.RankPorts.ChartWork
