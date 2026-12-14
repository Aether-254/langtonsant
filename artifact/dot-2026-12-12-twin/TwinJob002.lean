import TwinSearch

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TwinJob002 : ((((((((upperWork).drop 1).step).take 2).take 1).step).drop 5).take 2).good :=
  (b 1 l (d (b 12 (b 6 l l) (b 6 l l))))

end LangtonsAnt.RankPorts.TwinWall
