import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob071 : ((((((((deeper.work).drop 1).step).take 2).take 1).step).take 5).drop 2).good :=
  l


theorem DuskJob072 : (((((((((((deeper.work).drop 1).step).take 2).take 1).step).drop 5).take 2).take 1).step).take 10).good :=
  (b 5 (b 2 l (b 1 l l)) (b 2 l l))


theorem DuskJob073 : ((((((((((((deeper.work).drop 1).step).take 2).take 1).step).drop 5).take 2).take 1).step).drop 10).take 5).good :=
  (b 2 l (b 1 l (b 1 (d (b 5 (b 2 l l) (b 2 l l))) (d (b 2 l l)))))


theorem DuskJob074 : (((((((((((((deeper.work).drop 1).step).take 2).take 1).step).drop 5).take 2).take 1).step).drop 10).drop 5).take 2).good :=
  (b 1 l (d (b 21 (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l))) (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l))))))

end LangtonsAnt.RankPorts.TwinWall
