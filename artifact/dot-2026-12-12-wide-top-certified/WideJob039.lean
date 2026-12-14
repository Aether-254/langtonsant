import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob039 : (((((((((((((((((((((((((((r2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).take 27).drop 13).take 7).take 3).drop 1).take 1).step).drop 2).drop 1).step).drop 10).good :=
  (b 5 (b 2 l (b 1 l (b 1 (d (b 4 l l)) (d (b 10 (b 5 l l) (b 5 l l)))))) (b 2 l (b 1 l (b 1 (d (b 9 (b 4 l l) (b 5 l l))) (d (b 9 (b 4 l l) (b 4 l l)))))))

end LangtonsAnt.RankPorts.WideSight
