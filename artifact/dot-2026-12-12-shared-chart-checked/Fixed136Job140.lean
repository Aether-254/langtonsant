import Fixed136Roots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem Fixed136Job140 : ((((((((((p1).drop 1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).good :=
  (b 6 l (b 3 l (b 1 (d (b 7 l (b 3 (b 1 l (b 1 (d (b 10 (b 5 l l) (b 5 l l))) l)) (b 2 (b 1 l (d (b 6 l l))) l)))) (b 1 l (d (b 3 (b 1 l l) (b 1 l (b 1 (d (b 4 l (b 2 l (b 1 (d l) l)))) (d (b 2 (b 1 (d (b 19 (b 9 (b 4 l l) l) (b 9 (b 4 l l) l))) (d (b 27 (b 13 (b 6 l l) (b 7 l l)) (b 14 (b 7 l l) (b 7 l l))))) l))))))))))

end LangtonsAnt.RankPorts.ChartWork
