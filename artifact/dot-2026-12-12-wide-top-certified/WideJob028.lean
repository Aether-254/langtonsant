import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob028 : ((((((((((((r2).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).drop 2).good :=
  (b 1 (d (b 35 (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l))) (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l))))) (d (b 51 (b 25 (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))) (b 25 (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 6 l (b 3 l l)))))))

end LangtonsAnt.RankPorts.WideSight
