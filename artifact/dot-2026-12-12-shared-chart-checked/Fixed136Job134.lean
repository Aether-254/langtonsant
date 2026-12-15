import Fixed136Roots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem Fixed136Job134 : ((((((((((((p1).drop 1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).take 3).good :=
  (b 1 l (b 1 (d (b 6 (b 3 l l) (b 3 l l))) (d (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))))))

end LangtonsAnt.RankPorts.ChartWork
