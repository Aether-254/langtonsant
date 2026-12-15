import Fixed136Roots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem Fixed136Job020 : (((((((((p0).take 1).step).drop 8).take 4).drop 2).take 1).step).take 5).good :=
  (b 2 l (b 1 (d (b 12 (b 6 (b 3 l l) l) (b 6 l l))) (b 1 l (d (b 6 (b 3 l l) l)))))

end LangtonsAnt.RankPorts.ChartWork
