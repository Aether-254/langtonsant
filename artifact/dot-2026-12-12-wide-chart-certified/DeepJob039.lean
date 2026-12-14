import DeepRoots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DeepJob039 : (((((((((((((r0).drop 1).take 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).good :=
  (b 1 (d (b 12 (b 6 (b 3 l l) l) (b 6 (b 3 l l) l))) (d (b 10 (b 5 (b 2 l (b 1 l (b 1 (d (b 7 (b 3 l l) (b 4 l l))) l))) l) (b 5 (b 2 l (b 1 (d (b 6 l l)) (b 1 (d (b 25 (b 12 (b 6 l l) (b 6 l l)) (b 12 (b 6 l l) (b 6 l l)))) l))) (b 2 l (b 1 (d (b 6 l l)) l))))))

end LangtonsAnt.RankPorts.ChartWork
