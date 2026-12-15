import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob217 : ((((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).take 163).drop 81).take 41).take 20).good :=
  (b 10 (b 5 (b 2 l l) (b 2 l (b 1 l l))) (b 5 (b 2 l l) (b 2 l (b 1 l l))))


theorem DuskJob218 : ((((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).take 163).drop 81).take 41).drop 20).good :=
  (b 10 (b 5 (b 2 l l) (b 2 l (b 1 l l))) (b 5 (b 2 l l) (b 3 l l)))


theorem DuskJob219 : ((((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).take 163).drop 81).drop 41).take 20).good :=
  (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l)))


theorem DuskJob220 : ((((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).take 163).drop 81).drop 41).drop 20).good :=
  (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l)))


theorem DuskJob221 : ((((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).drop 163).take 81).take 40).take 20).good :=
  (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l)))


theorem DuskJob222 : ((((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).drop 163).take 81).take 40).drop 20).good :=
  (b 10 (b 5 (b 2 l l) (b 2 l (b 1 l l))) (b 5 (b 2 l l) (b 2 l l)))


theorem DuskJob223 : ((((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).drop 163).take 81).drop 40).take 20).good :=
  (b 10 (b 5 (b 2 l (b 1 l l)) (b 2 l l)) (b 5 (b 2 l l) (b 2 l (b 1 l l))))

end LangtonsAnt.RankPorts.TwinWall
