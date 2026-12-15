import Fixed136Roots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem Fixed136Job075 : (((((((p1).take 1).step).take 8).take 4).drop 2).take 1).good :=
  (d (b 27 (b 13 (b 6 l l) (b 7 l l)) (b 14 (b 7 l l) (b 7 l l))))

end LangtonsAnt.RankPorts.ChartWork
