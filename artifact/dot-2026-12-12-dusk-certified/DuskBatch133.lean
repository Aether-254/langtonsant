import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob133 : ((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).drop 5).drop 2).drop 1).take 1).good :=
  (d (b 2 l l))


theorem DuskJob134 : (((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 21).good :=
  (b 10 (b 5 (b 2 l (b 1 l l)) (b 2 l (b 1 l l))) (b 5 (b 2 l (b 1 l l)) (b 3 (b 1 l l) (b 1 l l))))


theorem DuskJob135 : (((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 21).good :=
  (b 10 (b 5 (b 2 l (b 1 l l)) (b 2 l (b 1 l l))) (b 5 (b 2 l (b 1 l l)) (b 3 (b 1 l l) (b 1 l l))))


theorem DuskJob136 : (((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).drop 5).drop 2).drop 1).drop 1).step).take 2).drop 1).good :=
  l


theorem DuskJob137 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).drop 5).drop 2).drop 1).drop 1).step).drop 2).good :=
  l


theorem DuskJob138 : ((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).take 3).take 1).good :=
  l


theorem DuskJob139 : (((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).take 3).drop 1).take 1).good :=
  (d (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))


theorem DuskJob140 : (((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).take 3).drop 1).drop 1).good :=
  (d (b 19 (b 9 (b 4 (b 2 l l) (b 2 l (b 1 l l))) (b 5 (b 2 l l) (b 2 l l))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l)))))

end LangtonsAnt.RankPorts.TwinWall
