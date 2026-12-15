import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob162 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).take 34).drop 17).drop 8).good :=
  (b 4 (b 2 (b 1 l (d (b 6 (b 3 l l) (b 3 l l)))) (b 1 (d (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l)))) l)) l)


theorem DuskJob163 : (((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).drop 34).take 17).take 8).take 4).take 2).take 1).good :=
  (d (b 10 (b 5 (b 2 l (b 1 l (b 1 l (d (b 5 (b 2 l l) (b 3 l l)))))) (b 2 (b 1 l l) l)) (b 5 (b 2 l l) (b 2 l (b 1 l l)))))


theorem DuskJob164 : (((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).drop 34).take 17).take 8).take 4).take 2).drop 1).step).take 16).good :=
  (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 (b 1 l (d l)) l) (b 2 l l)))


theorem DuskJob165 : ((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).drop 34).take 17).take 8).take 4).take 2).drop 1).step).drop 16).take 8).good :=
  (b 4 (b 2 l l) (b 2 l l))


theorem DuskJob166 : (((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).drop 34).take 17).take 8).take 4).take 2).drop 1).step).drop 16).drop 8).take 4).good :=
  (b 2 l l)


theorem DuskJob167 : ((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).drop 34).take 17).take 8).take 4).take 2).drop 1).step).drop 16).drop 8).drop 4).take 2).good :=
  l


theorem DuskJob168 : ((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).drop 34).take 17).take 8).take 4).take 2).drop 1).step).drop 16).drop 8).drop 4).drop 2).good :=
  (b 1 (d (b 24 (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) l)))) l)

end LangtonsAnt.RankPorts.TwinWall
