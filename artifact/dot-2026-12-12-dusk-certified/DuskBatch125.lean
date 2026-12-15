import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob125 : (((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).take 5).good :=
  (b 2 l (b 1 l (b 1 (d (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 l l))) (d (b 9 (b 4 (b 2 l l) (b 2 l (b 1 l l))) (b 4 (b 2 (b 1 l l) l) (b 2 l l)))))))


theorem DuskJob126 : ((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).drop 5).take 2).good :=
  (b 1 l (d (b 9 (b 4 (b 2 l l) (b 2 l (b 1 l (b 1 l (d (b 6 (b 3 l l) (b 3 l l))))))) (b 4 (b 2 (b 1 l (d (b 2 l l))) l) (b 2 l (b 1 (d l) l))))))


theorem DuskJob127 : (((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).drop 5).drop 2).take 1).step).take 6).good :=
  (b 3 l l)


theorem DuskJob128 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).drop 5).drop 2).take 1).step).drop 6).take 3).good :=
  l


theorem DuskJob129 : (((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).drop 5).drop 2).take 1).step).drop 6).drop 3).take 1).good :=
  (d (b 5 (b 2 l l) (b 3 l l)))


theorem DuskJob130 : ((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).drop 5).drop 2).take 1).step).drop 6).drop 3).drop 1).take 1).good :=
  l


theorem DuskJob131 : ((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).drop 5).drop 2).take 1).step).drop 6).drop 3).drop 1).drop 1).step).take 26).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l (b 2 l l))))


theorem DuskJob132 : ((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).drop 5).drop 2).take 1).step).drop 6).drop 3).drop 1).drop 1).step).drop 26).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l l) (b 3 l (b 2 (b 1 l l) l))))

end LangtonsAnt.RankPorts.TwinWall
