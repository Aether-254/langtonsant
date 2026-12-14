import DeepRoots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DeepJob017 : (((((((((r0).take 1).step).drop 8).take 4).take 2).drop 1).step).take 4).good :=
  (b 2 (b 1 l (d (b 75 (b 37 (b 18 (b 9 (b 4 l (b 2 l l)) (b 4 l (b 2 l l))) (b 9 (b 4 l l) (b 5 (b 2 l l) (b 2 l l)))) (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 9 (b 4 l l) (b 5 l l)))) (b 37 (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l (b 2 l l)) (b 5 (b 2 l l) (b 2 l l)))) (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 9 (b 4 l l) (b 5 l l))))))) (b 1 l (d (b 18 (b 9 (b 4 l (b 2 l l)) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l))))))

end LangtonsAnt.RankPorts.ChartWork
