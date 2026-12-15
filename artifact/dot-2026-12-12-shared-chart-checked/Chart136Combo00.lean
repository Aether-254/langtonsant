import Fixed136Roots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem Fixed136Job011 : ((((((((((p0).take 1).step).take 8).drop 4).take 2).drop 1).step).drop 5).drop 2).good :=
  (b 1 l (b 1 (d (b 6 l l)) (d (b 6 (b 3 l (b 1 (d (b 16 (b 8 l (b 4 l l)) (b 8 (b 4 l l) (b 4 l l)))) (b 1 l (d (b 15 (b 7 l (b 4 l l)) (b 7 l l)))))) (b 3 l (b 1 (d (b 9 (b 4 l l) (b 4 l l))) (b 1 l (d (b 26 (b 13 (b 6 l l) (b 6 l l)) (b 13 (b 6 l l) (b 7 l l)))))))))))

theorem Fixed136Job023 : (((((((((((p0).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).drop 1).good :=
  (b 1 l (d (b 6 (b 3 l (b 1 l (b 1 l (d (b 16 (b 8 (b 4 l l) l) (b 8 (b 4 l l) l)))))) (b 3 (b 1 l (b 1 (d (b 9 (b 4 l l) (b 4 l l))) l)) (b 1 (d (b 15 (b 7 l (b 4 l l)) (b 7 l l))) (b 1 l (d (b 26 (b 13 (b 6 l (b 3 l l)) (b 6 l l)) (b 13 (b 6 l l) (b 7 l l))))))))))

end LangtonsAnt.RankPorts.ChartWork
