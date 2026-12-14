import TwinSearch

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TwinJob018 : (((((((((((lowerWork).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).step).drop 55).good :=
  (b 27 (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l (b 2 l (b 1 l (d (b 6 l l))))))) (b 14 (b 7 (b 3 l l) l) (b 7 l (b 3 l l))))

end LangtonsAnt.RankPorts.TwinWall
