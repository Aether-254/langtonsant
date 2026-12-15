import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob082 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).take 9).take 4).drop 2).drop 1).step).drop 63).take 31).good :=
  (b 15 (b 7 (b 3 (b 1 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))


theorem DuskJob083 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).take 9).take 4).drop 2).drop 1).step).drop 63).drop 31).good :=
  (b 16 (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))

end LangtonsAnt.RankPorts.TwinWall
