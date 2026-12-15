import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob011 : (((((((((((((deeper.work).take 1).step).take 8).take 4).drop 2).drop 1).step).drop 84).drop 42).take 21).drop 10).take 5).good :=
  (b 2 l (b 1 l (b 1 l (d (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l)))))))

end LangtonsAnt.RankPorts.TwinWall
