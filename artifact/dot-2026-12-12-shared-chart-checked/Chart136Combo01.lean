import Fixed136Roots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem Fixed136Job029 : (((((((((p0).drop 1).take 1).step).take 2).take 1).step).take 5).drop 2).good :=
  (b 1 (d (b 6 (b 3 l l) l)) (b 1 (d (b 24 (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 12 (b 6 (b 3 l (b 1 l (b 1 l l))) (b 3 l (b 1 l (b 1 (d (b 4 l l)) l)))) (b 6 (b 3 l (b 1 l l)) (b 3 l (b 1 (d (b 5 l l)) (b 1 (d (b 7 (b 3 l l) (b 3 l l))) l))))))) l))

theorem Fixed136Job055 : ((((((((((((((((p0).drop 1).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 119).good :=
  (b 59 (b 29 (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 4 l l))) (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l)))) (b 30 (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 l (b 4 l l))) (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l)))))

end LangtonsAnt.RankPorts.ChartWork
