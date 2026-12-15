import FarWork

namespace LangtonsAnt.RankPorts.Far
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem FarJob028 : (((((((((((((((((((((southTopWork).step).take 1).step).drop 1).step).drop 2).take 1).step).take 1).step).drop 1).step).drop 1).step).drop 1).drop 1).step).drop 4).take 2).take 1).good :=
  (d (b 5 (b 2 (b 1 (d (b 25 (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))))) l) l) (b 2 (b 1 (d (b 34 (b 17 (b 8 (b 4 (b 2 l l) l) (b 4 (b 2 l l) (b 2 l l))) (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 l (b 2 l l)))) (b 17 (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 l (b 2 l l))) (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 l (b 2 l l)))))) (d (b 3 l l))) (b 1 l l))))

end LangtonsAnt.RankPorts.Far
