import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob045 : (((((((((((((((((deeper.work).take 1).step).drop 8).take 4).drop 2).drop 1).step).drop 14).drop 7).drop 3).drop 2).take 1).step).drop 4).take 2).take 1).good :=
  (d (b 16 (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l)))))


theorem DuskJob046 : (((((((((((((((((((deeper.work).take 1).step).drop 8).take 4).drop 2).drop 1).step).drop 14).drop 7).drop 3).drop 2).take 1).step).drop 4).take 2).drop 1).step).take 14).good :=
  (b 7 (b 3 l (b 2 l l)) (b 3 l (b 2 l l)))

end LangtonsAnt.RankPorts.TwinWall
