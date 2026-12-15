import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob242 : ((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).drop 1).step).drop 45).good :=
  (b 23 (b 11 (b 5 (b 2 l l) (b 3 (b 1 l (b 1 l (d l))) l)) (b 6 (b 3 l l) (b 3 (b 1 (d (b 1 l l)) l) l))) (b 11 (b 5 (b 2 l l) l) (b 6 l l)))


theorem DuskJob243 : ((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).drop 2).take 1).good :=
  (d (b 2 l (b 1 l (d (b 6 (b 3 l l) (b 3 l l))))))


theorem DuskJob244 : ((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).drop 2).drop 1).good :=
  (d (b 2 l (b 1 (d (b 10 (b 5 (b 2 l (b 1 l l)) (b 2 l (b 1 l l))) (b 5 (b 2 l l) (b 2 l l)))) l)))


theorem DuskJob245 : ((((deeper.work).drop 1).step).drop 2).good :=
  l

end LangtonsAnt.RankPorts.TwinWall
