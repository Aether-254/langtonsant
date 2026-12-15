import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob102 : ((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).take 5).drop 2).drop 1).drop 1).step).take 106).drop 53).take 26).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 6 (b 3 l l) (b 3 l l)))


theorem DuskJob103 : ((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).take 5).drop 2).drop 1).drop 1).step).take 106).drop 53).drop 26).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l (b 2 l l))))


theorem DuskJob104 : ((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).take 5).drop 2).drop 1).drop 1).step).drop 106).take 53).take 26).good :=
  (b 13 (b 6 (b 3 l (b 1 l l)) (b 3 l (b 2 l l))) (b 6 (b 3 l l) (b 3 l (b 2 l l))))

end LangtonsAnt.RankPorts.TwinWall
