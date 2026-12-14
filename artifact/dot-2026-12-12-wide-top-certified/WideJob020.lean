import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob020 : ((((((r2).take 1).step).drop 8).take 4).drop 2).good :=
  (b 1 (d (b 5 (b 2 l (b 1 (d (b 6 (b 3 l l) l)) (b 1 l (d (b 4 l l))))) (b 2 l (b 1 (d (b 27 (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))) (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) l)))) (b 1 l (d (b 6 (b 3 l (b 1 l (b 1 l (d (b 55 (b 27 (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))) (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l)))) (b 28 (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))) (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 l (b 3 l l))))))))) (b 3 (b 1 l (b 1 (d (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l)))) l)) (b 1 (d (b 21 (b 10 (b 5 l l) (b 5 l (b 3 l l))) (b 10 (b 5 l l) (b 5 l l)))) (b 1 l (d (b 24 (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 l l)))))))))))))) l)

end LangtonsAnt.RankPorts.WideSight
