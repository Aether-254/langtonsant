import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob191 : (((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).take 2).take 1).step).drop 110).drop 55).good :=
  (b 28 (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))) (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))))


theorem DuskJob192 : ((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).take 2).drop 1).good :=
  (d (b 15 (b 7 (b 3 (b 1 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l)))))


theorem DuskJob193 : (((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).take 75).take 37).good :=
  (b 18 (b 9 (b 4 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))))


theorem DuskJob194 : (((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).take 4).drop 2).take 1).step).take 75).drop 37).good :=
  (b 19 (b 9 (b 4 l (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))) (b 9 (b 4 l (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))))

end LangtonsAnt.RankPorts.TwinWall
