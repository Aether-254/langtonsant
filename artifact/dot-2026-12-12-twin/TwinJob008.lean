import TwinSearch

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TwinJob008 : (((((((((lowerWork).take 1).step).take 8).take 4).drop 2).drop 1).step).take 79).good :=
  (b 39 (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l))) (b 20 (b 10 (b 5 l l) (b 5 (b 2 l l) l)) (b 10 (b 5 l l) (b 5 l l))))

end LangtonsAnt.RankPorts.TwinWall
