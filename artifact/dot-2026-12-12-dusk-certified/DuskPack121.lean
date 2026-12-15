import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob121 : (((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).take 9).drop 4).drop 2).take 1).good :=
  (d (b 2 l l))


theorem DuskJob122 : ((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).take 9).drop 4).drop 2).drop 1).take 1).good :=
  (d (b 6 (b 3 (b 1 l l) l) (b 3 l l)))


theorem DuskJob123 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).take 9).drop 4).drop 2).drop 1).drop 1).step).take 20).good :=
  (b 10 (b 5 (b 2 l (b 1 l l)) (b 2 l (b 1 l l))) (b 5 (b 2 l (b 1 l l)) (b 2 l (b 1 l l))))


theorem DuskJob124 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 20).good :=
  (b 10 (b 5 (b 2 l (b 1 l l)) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l)))

end LangtonsAnt.RankPorts.TwinWall
