import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob141 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).drop 3).take 1).step).take 90).take 45).take 22).good :=
  (b 11 (b 5 (b 2 l (b 1 l l)) (b 3 (b 1 l l) (b 1 l l))) (b 5 (b 2 l (b 1 l l)) (b 3 (b 1 l l) (b 1 l l))))


theorem DuskJob142 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).drop 3).take 1).step).take 90).take 45).drop 22).good :=
  (b 11 (b 5 (b 2 l (b 1 l l)) (b 3 (b 1 l l) (b 1 l l))) (b 6 (b 3 (b 1 l l) (b 1 l l)) (b 3 (b 1 l l) (b 1 l l))))


theorem DuskJob143 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).drop 3).take 1).step).take 90).drop 45).take 22).good :=
  (b 11 (b 5 (b 2 l (b 1 l l)) (b 3 (b 1 l l) (b 1 l l))) (b 5 (b 2 l l) (b 3 l l)))


theorem DuskJob144 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).drop 3).take 1).step).take 90).drop 45).drop 22).good :=
  (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 6 (b 3 (b 1 l l) (b 1 l l)) (b 3 (b 1 l l) (b 1 l l))))


theorem DuskJob145 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).drop 3).take 1).step).drop 90).take 45).take 22).good :=
  (b 11 (b 5 (b 2 l (b 1 l l)) (b 3 (b 1 l l) l)) (b 5 (b 2 l l) (b 3 l l)))


theorem DuskJob146 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).drop 3).take 1).step).drop 90).take 45).drop 22).good :=
  (b 11 (b 5 (b 2 l l) (b 3 l (b 1 l l))) (b 6 (b 3 (b 1 l l) (b 1 l l)) (b 3 (b 1 l l) (b 1 l l))))

end LangtonsAnt.RankPorts.TwinWall
