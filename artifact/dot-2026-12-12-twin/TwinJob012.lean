import TwinSearch

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TwinJob012 : ((((((lowerWork).take 1).step).take 8).drop 4).drop 2).good :=
  (b 1 l (d (b 14 (b 7 (b 3 (b 1 l (b 1 (d (b 4 l l)) l)) (b 2 l l)) (b 3 l (b 2 l (b 1 l l)))) (b 7 (b 3 (b 1 l (b 1 (d (b 4 l l)) l)) l) (b 3 (b 1 (d (b 7 l l)) l) (b 2 l (b 1 (d (b 4 (b 2 l (b 1 (d (b 4 l l)) l)) (b 2 l (b 1 (d (b 4 l (b 2 l l))) l)))) (d l))))))))

end LangtonsAnt.RankPorts.TwinWall
