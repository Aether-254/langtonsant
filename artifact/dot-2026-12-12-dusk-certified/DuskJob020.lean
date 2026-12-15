import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob020 : (((((((((((deeper.work).take 1).step).take 8).drop 4).drop 2).drop 1).step).take 14).take 7).take 3).good :=
  (b 1 l (b 1 (d (b 15 (b 7 (b 3 (b 1 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 7 (b 3 (b 1 l l) (b 2 l l)) (b 4 l (b 2 l l))))) l))

end LangtonsAnt.RankPorts.TwinWall
