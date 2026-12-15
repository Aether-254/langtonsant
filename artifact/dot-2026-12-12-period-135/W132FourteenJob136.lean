import W132FourteenRoots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem W132FourteenJob136 : ((((((((((((((((((((((((((((u132W14_0).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).take 1).step).take 63).drop 31).take 16).drop 8).drop 4).drop 2).drop 1).good :=
  (d (b 7 (b 3 (b 1 l (b 1 l l)) (b 2 (b 1 l l) (b 1 l l))) (b 4 (b 2 (b 1 l l) (b 1 l l)) (b 2 (b 1 l l) (b 1 l l)))))

end LangtonsAnt.RankPorts.ChartWork
