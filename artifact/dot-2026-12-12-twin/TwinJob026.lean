import TwinSearch

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TwinJob026 : ((((((((((((lowerWork).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).drop 5).drop 2).good :=
  (b 1 (d (b 31 (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))) (b 16 (b 8 l l) (b 8 l l)))) (b 1 (d (b 10 (b 5 l (b 2 (b 1 l (d (b 5 l l))) l)) (b 5 l (b 2 (b 1 l (d (b 5 l l))) l)))) l))

end LangtonsAnt.RankPorts.TwinWall
