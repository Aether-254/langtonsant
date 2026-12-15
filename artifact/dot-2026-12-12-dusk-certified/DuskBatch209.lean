import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob209 : (((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).take 1).step).drop 7).drop 3).good :=
  (b 2 (b 1 l (d (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l (b 1 l (b 1 l (d (b 4 l l))))))))) (b 1 (d (b 2 l (b 1 (d l) l))) l))


theorem DuskJob210 : (((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).take 1).good :=
  l


theorem DuskJob211 : (((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).take 3).good :=
  (b 1 (d (b 7 (b 3 (b 1 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l)))) l)


theorem DuskJob212 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).take 1).good :=
  (d (b 2 l l))


theorem DuskJob213 : ((((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).take 163).take 81).take 40).take 20).good :=
  (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l)))


theorem DuskJob214 : ((((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).take 163).take 81).take 40).drop 20).good :=
  (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l (b 1 l l)) (b 2 l l)))


theorem DuskJob215 : ((((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).take 163).take 81).drop 40).take 20).good :=
  (b 10 (b 5 (b 2 l (b 1 l l)) (b 2 l l)) (b 5 (b 2 l l) (b 2 l (b 1 l l))))


theorem DuskJob216 : ((((((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 4).take 2).take 1).step).take 163).take 81).drop 40).drop 20).good :=
  (b 10 (b 5 (b 2 l l) (b 2 l (b 1 l l))) (b 5 (b 2 l l) (b 3 (b 1 l l) (b 1 l l))))

end LangtonsAnt.RankPorts.TwinWall
