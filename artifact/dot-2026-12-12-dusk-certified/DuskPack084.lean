import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob084 : ((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).take 9).drop 4).take 2).good :=
  l


theorem DuskJob085 : (((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).take 9).drop 4).drop 2).take 1).good :=
  l


theorem DuskJob086 : ((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).take 9).drop 4).drop 2).drop 1).take 1).good :=
  (d (b 6 (b 3 (b 1 l l) (b 1 l l)) (b 3 l l)))


theorem DuskJob087 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).take 9).drop 4).drop 2).drop 1).drop 1).step).take 26).good :=
  (b 13 (b 6 (b 3 (b 1 l l) (b 1 l l)) (b 3 (b 1 l l) (b 2 l l))) (b 6 (b 3 (b 1 l l) (b 1 l l)) (b 3 (b 1 l l) (b 2 l l))))

end LangtonsAnt.RankPorts.TwinWall
