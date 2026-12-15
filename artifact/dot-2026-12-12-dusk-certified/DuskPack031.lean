import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob031 : (((((((((((((((((deeper.work).take 1).step).take 8).drop 4).drop 2).drop 1).step).drop 14).drop 7).drop 3).drop 2).take 1).step).drop 4).drop 2).drop 1).good :=
  (d (b 6 (b 3 l l) (b 3 l (b 2 l (b 1 l (d (b 6 (b 3 l l) (b 3 l l))))))))


theorem DuskJob032 : (((((((((((((deeper.work).take 1).step).take 8).drop 4).drop 2).drop 1).step).drop 14).drop 7).drop 3).drop 2).drop 1).good :=
  (d (b 3 (b 1 l (b 1 l (d (b 4 l (b 2 l l))))) (b 1 l (b 1 l (d l)))))


theorem DuskJob033 : ((((((deeper.work).take 1).step).drop 8).take 4).take 2).good :=
  l

end LangtonsAnt.RankPorts.TwinWall
