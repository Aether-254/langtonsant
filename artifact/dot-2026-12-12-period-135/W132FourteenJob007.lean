import W132FourteenRoots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem W132FourteenJob007 : (((((((((((u132W14_0).take 1).step).take 8).take 4).drop 2).drop 1).step).take 84).drop 42).take 21).good :=
  (b 10 (b 5 (b 2 l l) (b 2 l (b 1 l (b 1 (d (b 2 l l)) l)))) (b 5 (b 2 (b 1 (d l) l) l) (b 3 l l)))

end LangtonsAnt.RankPorts.ChartWork
