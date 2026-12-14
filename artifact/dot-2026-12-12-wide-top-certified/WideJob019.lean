import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob019 : ((((((r2).take 1).step).drop 8).take 4).take 2).good :=
  (b 1 l (d (b 4 (b 2 (b 1 l (d (b 34 (b 17 (b 8 (b 4 l l) (b 4 l (b 2 l l))) (b 8 (b 4 l l) (b 4 l (b 2 l l)))) (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l)))))) (b 1 l (d (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 5 l (b 3 l l)))))) (b 2 (b 1 l (d (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))))) (b 1 l (d (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) l))))))))

end LangtonsAnt.RankPorts.WideSight
