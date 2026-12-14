import TwinSearch

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TwinJob000 : ((upperWork).take 1).good :=
  (d (b 8 (b 4 (b 2 (b 1 l (d (b 12 (b 6 l l) (b 6 l l)))) (b 1 (d (b 12 (b 6 l l) (b 6 l l))) l)) (b 2 (b 1 l (d (b 4 l (b 2 l l)))) (b 1 (d (b 4 l l)) l))) (b 4 (b 2 (b 1 l (d (b 4 l l))) (b 1 (d (b 4 l (b 2 l l))) l)) l)))

end LangtonsAnt.RankPorts.TwinWall
