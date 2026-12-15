import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob155 : (((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).take 34).take 17).take 8).take 4).drop 2).take 1).step).take 22).good :=
  (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 5 (b 2 l (b 1 l l)) (b 3 l l)))


theorem DuskJob156 : (((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).take 34).take 17).take 8).take 4).drop 2).take 1).step).drop 22).good :=
  (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))


theorem DuskJob157 : (((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).take 34).take 17).take 8).take 4).drop 2).drop 1).good :=
  l


theorem DuskJob158 : (((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).take 34).take 17).take 8).drop 4).good :=
  (b 2 (b 1 (d (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 6 (b 3 l l) (b 3 l (b 2 l l))))) (d (b 2 l l))) l)


theorem DuskJob159 : (((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).take 34).take 17).drop 8).take 4).good :=
  (b 2 l (b 1 l (d (b 6 (b 3 l l) (b 3 l l)))))


theorem DuskJob160 : (((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).take 34).take 17).drop 8).drop 4).good :=
  (b 2 (b 1 (d (b 6 (b 3 l l) (b 3 l l))) l) (b 1 (d (b 7 (b 3 l (b 2 l l)) (b 3 l l))) l))


theorem DuskJob161 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).take 34).drop 17).take 8).good :=
  (b 4 (b 2 l (b 1 l (d (b 2 l l)))) l)

end LangtonsAnt.RankPorts.TwinWall
