import TwinSearch

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TwinJob024 : ((((((((((((lowerWork).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).take 5).drop 2).good :=
  (b 1 l (b 1 l (d (b 66 (b 33 (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))) (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l)))) (b 33 (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))) (b 17 (b 8 l (b 4 l l)) (b 8 l (b 4 l l))))))))

end LangtonsAnt.RankPorts.TwinWall
