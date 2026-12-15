import W132FourteenRoots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem W132FourteenJob051 : (((((((((((((((((u132W14_0).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).take 5).drop 2).drop 1).drop 1).step).drop 46).take 23).good :=
  (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))

end LangtonsAnt.RankPorts.ChartWork
