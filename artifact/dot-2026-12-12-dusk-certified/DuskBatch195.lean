import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob195 : (((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).drop 75).take 38).good :=
  (b 19 (b 9 (b 4 l (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))) (b 9 (b 4 l (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))))


theorem DuskJob196 : (((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).drop 75).drop 38).good :=
  (b 19 (b 9 (b 4 l l) (b 5 l (b 2 (b 1 l l) (b 1 (d (b 6 (b 3 l l) (b 3 l l))) l)))) (b 9 (b 4 l (b 2 l (b 1 (d (b 3 l l)) l))) (b 5 l l)))


theorem DuskJob197 : ((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).drop 1).good :=
  (d (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))))


theorem DuskJob198 : (((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 4).take 2).good :=
  (b 1 (d (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 5 (b 2 l l) l))) l)


theorem DuskJob199 : ((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 4).drop 2).take 1).step).take 38).good :=
  (b 19 (b 9 (b 4 l (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))) (b 9 (b 4 l (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))))


theorem DuskJob200 : ((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 4).drop 2).take 1).step).drop 38).good :=
  (b 19 (b 9 (b 4 l (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))) (b 10 (b 5 l l) (b 5 l l)))

end LangtonsAnt.RankPorts.TwinWall
