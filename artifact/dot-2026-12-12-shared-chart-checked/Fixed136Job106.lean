import Fixed136Roots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem Fixed136Job106 : ((((((((((((p1).drop 1).take 1).step).drop 2).take 1).step).take 1).step).drop 21).take 10).take 5).good :=
  (b 2 (b 1 (d (b 4 l l)) l) (b 1 l (b 1 (d (b 10 (b 5 l l) (b 5 l l))) l)))

end LangtonsAnt.RankPorts.ChartWork
