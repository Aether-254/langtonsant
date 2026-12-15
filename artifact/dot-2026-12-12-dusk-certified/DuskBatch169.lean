import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob169 : ((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).drop 34).take 17).take 8).take 4).drop 2).good :=
  (b 1 l (d (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))))


theorem DuskJob170 : (((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).drop 34).take 17).take 8).drop 4).good :=
  (b 2 (b 1 (d (b 6 (b 3 l l) (b 3 l l))) l) (b 1 l (d (b 4 l l))))


theorem DuskJob171 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).drop 34).take 17).drop 8).good :=
  (b 4 (b 2 l l) (b 2 l l))


theorem DuskJob172 : (((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).drop 34).drop 17).good :=
  (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l)))


theorem DuskJob173 : (((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).take 1).good :=
  l


theorem DuskJob174 : (((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).take 5).take 2).take 1).step).take 22).good :=
  (b 11 (b 5 (b 2 l (b 1 l l)) (b 3 l (b 1 l l))) (b 5 (b 2 l l) (b 3 l (b 1 l l))))


theorem DuskJob175 : (((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).take 5).take 2).take 1).step).drop 22).good :=
  (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 5 (b 2 l (b 1 l (b 1 (d (b 4 l (b 2 l l))) l))) (b 3 l l)))


theorem DuskJob176 : (((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).take 5).take 2).drop 1).good :=
  l

end LangtonsAnt.RankPorts.TwinWall
