import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob229 : ((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).drop 2).take 1).step).take 60).drop 30).good :=
  (b 15 (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) l)) (b 7 (b 3 l (b 2 l l)) (b 4 l l)))


theorem DuskJob230 : ((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).drop 2).take 1).step).drop 60).take 30).good :=
  (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 (b 2 l (b 1 (d (b 3 l l)) (d (b 2 l l)))) l)))


theorem DuskJob231 : ((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).drop 2).take 1).step).drop 60).drop 30).good :=
  (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l)))


theorem DuskJob232 : (((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).drop 2).drop 1).good :=
  l


theorem DuskJob233 : ((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).drop 4).take 2).good :=
  (b 1 (d (b 8 (b 4 l l) (b 4 l l))) l)


theorem DuskJob234 : (((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).drop 4).drop 2).take 1).step).take 36).good :=
  (b 18 (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 l (b 2 l l))))


theorem DuskJob235 : (((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).drop 4).drop 2).take 1).step).drop 36).good :=
  (b 18 (b 9 (b 4 l (b 2 l l)) (b 4 l l)) (b 9 (b 4 l (b 2 l l)) (b 4 l l)))


theorem DuskJob236 : (((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).drop 4).drop 2).drop 1).good :=
  l

end LangtonsAnt.RankPorts.TwinWall
