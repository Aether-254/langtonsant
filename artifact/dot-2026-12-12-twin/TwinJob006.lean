import TwinSearch

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TwinJob006 : ((((((lowerWork).take 1).step).take 8).take 4).take 2).good :=
  (b 1 l (d (b 26 (b 13 (b 6 l l) (b 6 l l)) (b 13 (b 6 l l) l))))

end LangtonsAnt.RankPorts.TwinWall
