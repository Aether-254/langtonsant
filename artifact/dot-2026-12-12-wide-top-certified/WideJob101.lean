import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob101 : (((((((((((((((((((((((((((r2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 33).drop 16).good :=
  (b 8 (b 4 l l) (b 4 (b 2 (b 1 (d (b 63 (b 31 (b 15 (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 8 (b 4 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l)))) (b 16 (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 l (b 2 l l))) (b 8 (b 4 l l) (b 4 l l)))) (b 32 (b 16 (b 8 (b 4 l (b 2 l l)) (b 4 l (b 2 l l))) (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 l l))) (b 16 (b 8 (b 4 l l) (b 4 (b 2 l l) l)) (b 8 (b 4 l l) (b 4 l l)))))) l) l) l))

end LangtonsAnt.RankPorts.WideSight
