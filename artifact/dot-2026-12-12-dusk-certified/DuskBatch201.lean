import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob201 : ((((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 4).drop 2).drop 1).good :=
  (d (b 4 (b 2 l l) (b 2 l l)))


theorem DuskJob202 : ((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).take 6).good :=
  l


theorem DuskJob203 : (((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).take 3).good :=
  l


theorem DuskJob204 : ((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).take 1).step).take 7).good :=
  (b 3 l l)


theorem DuskJob205 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).take 1).step).drop 7).take 3).take 1).good :=
  (d (b 2 l l))


theorem DuskJob206 : (((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).take 1).step).drop 7).take 3).drop 1).take 1).step).take 16).good :=
  (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 (b 1 l l) l) (b 2 l (b 1 l l))))


theorem DuskJob207 : (((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).take 1).step).drop 7).take 3).drop 1).take 1).step).drop 16).good :=
  (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 l (b 2 (b 1 l (d (b 6 (b 3 l l) (b 3 l l)))) (b 1 (d (b 3 l l)) l))))


theorem DuskJob208 : (((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).take 1).step).drop 7).take 3).drop 1).drop 1).good :=
  (d (b 4 (b 2 l l) (b 2 l l)))

end LangtonsAnt.RankPorts.TwinWall
