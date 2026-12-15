import W132FourteenRoots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem W132FourteenJob146 : (((((((((((((((((((((((((u132W14_0).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).drop 1).step).take 45).take 22).take 11).take 5).good :=
  (b 2 l (b 1 (d (b 9 (b 4 (b 2 l l) (b 2 l (b 1 l l))) (b 4 (b 2 l l) (b 2 l (b 1 l l))))) l))

end LangtonsAnt.RankPorts.ChartWork
