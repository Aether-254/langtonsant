import Fixed136Roots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem Fixed136Job078 : (((((((((((p1).take 1).step).take 8).take 4).drop 2).drop 1).step).drop 84).drop 42).take 21).good :=
  (b 10 (b 5 (b 2 (b 1 (d (b 3 l l)) (d (b 3 l l))) (b 1 l (b 1 (d (b 3 l l)) (d (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))))))) (b 2 (b 1 (d (b 8 (b 4 l l) (b 4 l l))) (d l)) (b 1 l (b 1 (d l) l)))) (b 5 (b 2 l (b 1 l (b 1 l (d (b 11 (b 5 l l) (b 5 l l)))))) (b 3 (b 1 (d (b 6 (b 3 l l) (b 3 l l))) (b 1 l l)) (b 1 l l))))

end LangtonsAnt.RankPorts.ChartWork
