import DeepRoots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DeepJob034 : ((((((((((((((r0).drop 1).take 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).take 1).step).drop 2).take 1).good :=
  (d (b 38 (b 19 (b 9 (b 4 l (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))) (b 9 (b 4 l (b 2 l l)) (b 5 (b 2 l l) (b 2 l l)))) (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 9 (b 4 l l) (b 5 l l)))))

end LangtonsAnt.RankPorts.ChartWork
