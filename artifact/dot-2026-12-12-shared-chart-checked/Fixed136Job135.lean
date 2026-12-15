import Fixed136Roots

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem Fixed136Job135 : (((((((((((((p1).drop 1).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).drop 3).take 1).good :=
  (d (b 72 (b 36 (b 18 (b 9 (b 4 l (b 2 l l)) (b 4 l (b 2 l l))) (b 9 (b 4 l l) (b 4 l l))) (b 18 (b 9 (b 4 l (b 2 l l)) (b 4 l (b 2 l l))) (b 9 (b 4 l l) (b 4 l l)))) (b 36 (b 18 (b 9 (b 4 l l) (b 4 l (b 2 l l))) (b 9 (b 4 l l) (b 4 l l))) (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l))))))

end LangtonsAnt.RankPorts.ChartWork
