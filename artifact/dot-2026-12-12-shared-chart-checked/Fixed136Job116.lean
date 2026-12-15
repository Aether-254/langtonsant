import Fixed136Roots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem Fixed136Job116 : (((((((((((p1).drop 1).take 1).step).drop 2).take 1).step).drop 1).step).take 12).drop 6).good :=
  (b 3 l (b 1 (d (b 9 (b 4 l l) (b 4 l l))) (b 1 (d (b 4 l l)) (d (b 42 (b 21 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l))) (b 21 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l))))))))

end LangtonsAnt.RankPorts.ChartWork
