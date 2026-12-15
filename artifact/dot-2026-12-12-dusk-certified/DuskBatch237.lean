import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob237 : (((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).take 1).step).take 71).take 35).good :=
  (b 17 (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 l (b 2 l (b 1 l l)))))


theorem DuskJob238 : (((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).take 1).step).take 71).drop 35).good :=
  (b 18 (b 9 (b 4 (b 2 l l) (b 2 l (b 1 l l))) (b 4 (b 2 l l) (b 2 l l))) (b 9 (b 4 l (b 2 l l)) (b 4 l (b 2 l l))))


theorem DuskJob239 : (((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).take 1).step).drop 71).take 35).good :=
  (b 17 (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 l (b 2 l l))) (b 9 (b 4 l (b 2 l l)) (b 4 l l)))


theorem DuskJob240 : (((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).take 1).step).drop 71).drop 35).good :=
  (b 18 (b 9 (b 4 l (b 2 l l)) (b 4 l (b 2 l l))) (b 9 (b 4 l (b 2 l l)) (b 4 l l)))


theorem DuskJob241 : ((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).drop 1).step).take 45).good :=
  (b 22 (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 5 (b 2 l l) (b 3 l l))) (b 11 (b 5 l (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))))

end LangtonsAnt.RankPorts.TwinWall
