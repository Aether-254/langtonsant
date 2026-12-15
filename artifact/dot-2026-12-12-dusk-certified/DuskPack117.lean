import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob117 : (((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).drop 5).drop 2).drop 1).take 1).step).drop 19).drop 9).good :=
  (b 5 (b 2 l l) (b 2 (b 1 l (d (b 6 (b 3 l l) (b 3 l l)))) (b 1 (d l) (b 1 l (d (b 4 l l))))))


theorem DuskJob118 : ((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).drop 5).drop 2).drop 1).drop 1).good :=
  l


theorem DuskJob119 : (((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).take 9).take 4).good :=
  (b 2 (b 1 l l) l)


theorem DuskJob120 : ((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).take 9).drop 4).take 2).good :=
  l

end LangtonsAnt.RankPorts.TwinWall
