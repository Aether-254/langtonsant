import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob033 : ((((((((((((((((r2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).take 55).good :=
  (b 27 (b 13 (b 6 (b 3 l (b 1 l (b 1 (d l) l))) (b 3 l (b 2 (b 1 l (d (b 1 (d (b 1 (d (b 24 (b 12 (b 6 l l) (b 6 l l)) (b 12 (b 6 l l) (b 6 l l)))) (d l))) (d (b 3 (b 1 l (b 1 (d (b 66 (b 33 (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 l (b 4 l l))) (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) l))) (b 33 (b 16 (b 8 l l) (b 8 (b 4 l l) (b 4 l l))) (b 16 (b 8 (b 4 l l) l) (b 8 l l))))) (d (b 32 (b 16 (b 8 (b 4 l l) l) (b 8 (b 4 l l) l)) (b 16 (b 8 l l) (b 8 l l)))))) (b 1 l (b 1 (d (b 4 l (b 2 (b 1 l l) (b 1 l (d (b 1 l (b 1 l l))))))) (d (b 4 l (b 2 l l)))))))))) l))) (b 7 (b 3 l l) (b 3 l l))) (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) l)))

end LangtonsAnt.RankPorts.WideSight
