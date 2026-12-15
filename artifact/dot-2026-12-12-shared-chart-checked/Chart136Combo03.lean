import Fixed136Roots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem Fixed136Job092 : ((((((((((p1).take 1).step).drop 8).take 4).drop 2).drop 1).step).drop 14).take 7).good :=
  (b 3 (b 1 (d (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l)))) (b 1 (d (b 3 l l)) l)) (b 2 (b 1 (d (b 4 l l)) l) (b 1 l (d (b 21 (b 10 (b 5 (b 2 l l) l) (b 5 l (b 3 l l))) (b 10 (b 5 l l) (b 5 l l)))))))

theorem Fixed136Job096 : ((((((((((p1).take 1).step).drop 8).drop 4).drop 2).drop 1).step).take 4).take 2).good :=
  (b 1 (d (b 42 (b 21 (b 10 (b 5 l (b 2 l l)) (b 5 l (b 3 l l))) (b 10 (b 5 l l) (b 5 (b 2 l l) (b 3 l l)))) (b 21 (b 10 (b 5 l l) (b 5 l l)) (b 11 (b 5 l (b 3 l l)) (b 5 l l))))) (d (b 9 (b 4 l l) (b 4 l l))))

end LangtonsAnt.RankPorts.ChartWork
