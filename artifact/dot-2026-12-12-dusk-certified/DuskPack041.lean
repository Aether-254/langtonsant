import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob041 : (((((((((((deeper.work).take 1).step).drop 8).take 4).drop 2).drop 1).step).drop 14).take 7).drop 3).good :=
  (b 2 (b 1 (d (b 2 l l)) l) (b 1 (d l) (d (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 3 l l))))))


theorem DuskJob042 : (((((((((((deeper.work).take 1).step).drop 8).take 4).drop 2).drop 1).step).drop 14).drop 7).take 3).good :=
  (b 1 (d (b 6 (b 3 l l) (b 3 l l))) l)


theorem DuskJob043 : ((((((((((((deeper.work).take 1).step).drop 8).take 4).drop 2).drop 1).step).drop 14).drop 7).drop 3).take 2).good :=
  (b 1 (d (b 2 l (b 1 l (b 1 l (d (b 3 l (b 2 l l))))))) (d (b 2 l l)))


theorem DuskJob044 : (((((((((((((((deeper.work).take 1).step).drop 8).take 4).drop 2).drop 1).step).drop 14).drop 7).drop 3).drop 2).take 1).step).take 4).good :=
  l

end LangtonsAnt.RankPorts.TwinWall
