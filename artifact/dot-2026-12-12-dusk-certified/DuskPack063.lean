import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob063 : (((((((((((((((deeper.work).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).step).drop 55).take 27).drop 13).drop 7).take 3).good :=
  (b 1 l (b 1 (d (b 3 (b 1 l l) (b 1 l l))) l))


theorem DuskJob064 : (((((((((((((((deeper.work).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).step).drop 55).take 27).drop 13).drop 7).drop 3).good :=
  (b 2 l (b 1 l (d (b 18 (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 l (b 2 l l)))))))


theorem DuskJob065 : (((((((((((((deeper.work).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).step).drop 55).drop 27).take 14).good :=
  (b 7 (b 3 (b 1 l (b 1 (d (b 3 l l)) l)) l) (b 3 l l))


theorem DuskJob066 : ((((((((((((((deeper.work).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).step).drop 55).drop 27).drop 14).take 7).good :=
  (b 3 l (b 2 (b 1 (d (b 2 l l)) l) l))

end LangtonsAnt.RankPorts.TwinWall
