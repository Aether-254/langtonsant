import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob224 : ((((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).drop 163).take 81).drop 40).drop 20).good :=
  (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l (b 1 l l)) (b 3 l l)))


theorem DuskJob225 : (((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).drop 163).drop 81).take 41).good :=
  (b 20 (b 10 (b 5 (b 2 l l) (b 2 l (b 1 l l))) (b 5 (b 2 l l) (b 2 l (b 1 l l)))) (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l))))


theorem DuskJob226 : (((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).drop 163).drop 81).drop 41).good :=
  (b 20 (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))) (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l))))


theorem DuskJob227 : (((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).drop 1).good :=
  (d (b 10 (b 5 (b 2 l (b 1 l l)) (b 2 l (b 1 l l))) (b 5 (b 2 l (b 1 l l)) (b 2 l (b 1 l l)))))


theorem DuskJob228 : ((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).drop 2).take 1).step).take 60).take 30).good :=
  (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l (b 2 l l)) (b 4 l (b 2 l l))))

end LangtonsAnt.RankPorts.TwinWall
