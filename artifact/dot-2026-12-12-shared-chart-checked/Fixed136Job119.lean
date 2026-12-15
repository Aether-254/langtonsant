import Fixed136Roots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem Fixed136Job119 : ((((((((((((p1).drop 1).take 1).step).drop 2).take 1).step).drop 1).step).drop 12).drop 6).drop 3).good :=
  (b 1 (d (b 5 (b 2 (b 1 (d (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 9 (b 4 l l) (b 5 l l)))) l) (b 1 l (b 1 l (d (b 7 l l))))) (b 2 (b 1 (d (b 6 l l)) l) (b 1 l (b 1 l (d (b 4 (b 2 l l) (b 2 (b 1 (d (b 7 l l)) l) (b 1 (d (b 8 l l)) l))))))))) (b 1 l (d (b 3 (b 1 l (b 1 l (d (b 4 l (b 2 l (b 1 (d l) l)))))) (b 1 l (b 1 l (d (b 2 (b 1 (d (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 9 l l))) l) (b 1 (d (b 27 (b 13 (b 6 l l) (b 7 l l)) (b 14 (b 7 l l) (b 7 l l)))) l)))))))))

end LangtonsAnt.RankPorts.ChartWork
