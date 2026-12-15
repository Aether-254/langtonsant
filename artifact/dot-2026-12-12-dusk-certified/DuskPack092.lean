import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob092 : (((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).take 5).take 2).take 1).step).take 110).drop 55).drop 27).good :=
  (b 14 (b 7 (b 3 (b 1 l l) (b 2 l l)) (b 3 (b 1 l l) (b 2 l l))) (b 7 (b 3 (b 1 l l) (b 2 l l)) (b 3 (b 1 l l) (b 2 l l))))


theorem DuskJob093 : (((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).take 5).take 2).take 1).step).drop 110).take 55).take 27).good :=
  (b 13 (b 6 (b 3 (b 1 l l) (b 1 l l)) (b 3 (b 1 l l) (b 2 l l))) (b 7 (b 3 (b 1 l l) (b 2 l l)) (b 3 (b 1 l l) (b 2 l l))))

end LangtonsAnt.RankPorts.TwinWall
