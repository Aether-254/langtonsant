import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob147 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).drop 3).take 1).step).drop 90).drop 45).take 22).good :=
  (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 5 (b 2 l l) (b 3 l l)))


theorem DuskJob148 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).drop 3).take 1).step).drop 90).drop 45).drop 22).good :=
  (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))


theorem DuskJob149 : ((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).drop 3).drop 1).good :=
  (b 1 l (d (b 4 l (b 2 l l))))


theorem DuskJob150 : ((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).take 3).take 1).good :=
  (d (b 9 (b 4 l (b 2 l l)) (b 4 l l)))


theorem DuskJob151 : (((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).take 3).drop 1).take 1).step).take 42).good :=
  (b 21 (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l))) (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l))))


theorem DuskJob152 : (((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).take 3).drop 1).take 1).step).drop 42).good :=
  (b 21 (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l))) (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 l l)))


theorem DuskJob153 : (((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).take 3).drop 1).drop 1).good :=
  l


theorem DuskJob154 : ((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).take 34).take 17).take 8).take 4).take 2).good :=
  (b 1 (d (b 3 (b 1 l l) (b 2 l l))) (d (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) l))))

end LangtonsAnt.RankPorts.TwinWall
