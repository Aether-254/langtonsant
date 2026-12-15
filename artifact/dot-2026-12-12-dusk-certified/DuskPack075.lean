import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob075 : (((((((((((((deeper.work).drop 1).step).take 2).take 1).step).drop 5).take 2).take 1).step).drop 10).drop 5).drop 2).good :=
  (b 1 (d (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l)))) (b 1 l (d (b 2 l l))))


theorem DuskJob076 : (((((((((deeper.work).drop 1).step).take 2).take 1).step).drop 5).take 2).drop 1).good :=
  l


theorem DuskJob077 : ((((((((deeper.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).good :=
  l


theorem DuskJob078 : ((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).take 9).take 4).take 2).good :=
  (b 1 l (d (b 3 (b 1 l l) l)))

end LangtonsAnt.RankPorts.TwinWall
