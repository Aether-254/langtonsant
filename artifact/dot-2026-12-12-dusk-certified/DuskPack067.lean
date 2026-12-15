import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob067 : (((((((((((((((deeper.work).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).step).drop 55).drop 27).drop 14).drop 7).take 3).good :=
  l


theorem DuskJob068 : ((((((((((((((((deeper.work).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).step).drop 55).drop 27).drop 14).drop 7).drop 3).take 2).good :=
  (b 1 l (d (b 1 l l)))


theorem DuskJob069 : ((((((((((((((((deeper.work).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).step).drop 55).drop 27).drop 14).drop 7).drop 3).drop 2).good :=
  (b 1 l (d (b 2 (b 1 (d (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 3 l (b 2 l l))))) l) l)))


theorem DuskJob070 : (((((((((deeper.work).drop 1).step).take 2).take 1).step).take 5).take 2).drop 1).good :=
  l

end LangtonsAnt.RankPorts.TwinWall
