import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob177 : (((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).take 5).drop 2).take 1).step).take 6).good :=
  (b 3 (b 1 (d (b 5 (b 2 l l) (b 3 l l))) l) (b 1 l (b 1 l l)))


theorem DuskJob178 : (((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).take 5).drop 2).take 1).step).drop 6).good :=
  (b 3 (b 1 l (b 1 (d (b 3 l l)) l)) (b 1 l (b 1 (d (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))) l)))


theorem DuskJob179 : (((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).take 5).drop 2).drop 1).good :=
  l


theorem DuskJob180 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).take 2).good :=
  l


theorem DuskJob181 : (((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).take 1).good :=
  l


theorem DuskJob182 : (((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).take 1).step).take 6).take 3).good :=
  (b 1 (d (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l)))) l)


theorem DuskJob183 : (((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).take 1).step).take 6).drop 3).good :=
  (b 1 (d (b 14 (b 7 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 3 l l)))) (b 1 (d (b 3 l l)) l))


theorem DuskJob184 : ((((((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).drop 1).step).drop 5).drop 2).drop 1).take 1).step).drop 6).good :=
  (b 3 l (b 1 (d (b 9 (b 4 l (b 2 l l)) (b 4 l l))) l))

end LangtonsAnt.RankPorts.TwinWall
