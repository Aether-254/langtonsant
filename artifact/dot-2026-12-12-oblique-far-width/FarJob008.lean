import FarWork

namespace LangtonsAnt.RankPorts.Far
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem FarJob008 : ((((((((((((((((((southTopWork).step).take 1).step).drop 1).step).drop 2).take 1).step).take 1).step).drop 1).step).take 1).step).take 1).step).drop 5).good :=
  (b 3 (b 1 l (b 1 l (d (b 2 (b 1 (d (b 7 (b 3 l (b 2 (b 1 l l) (b 1 (d l) l))) (b 4 l l))) (d (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))) (b 1 (d (b 10 (b 5 (b 2 l l) (b 2 l (b 1 l l))) (b 5 (b 2 l l) (b 2 l l)))) (d (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 6 (b 3 l l) (b 3 l (b 2 l l)))))))))) (b 1 (d (b 2 (b 1 (d (b 4 (b 2 l l) (b 2 l l))) l) (b 1 (d (b 6 (b 3 l l) (b 3 l (b 2 l l)))) l))) (b 1 (d (b 2 (b 1 (d (b 4 (b 2 (b 1 l (d (b 3 l l))) l) l)) (d (b 4 (b 2 l l) (b 2 l l)))) (b 1 (d (b 3 (b 1 l l) l)) (d (b 3 l l))))) (d (b 2 (b 1 (d (b 2 (b 1 (d l) l) l)) l) (b 1 (d (b 1 l l)) l))))))

end LangtonsAnt.RankPorts.Far
