import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob112 : ((((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).drop 5).drop 2).take 1).step).take 40).drop 20).good :=
  (b 10 (b 5 (b 2 l l) (b 2 (b 1 (d l) l) l)) (b 5 (b 2 l l) (b 2 l (b 1 (d (b 2 l l)) l))))


theorem DuskJob113 : (((((((((((((((deeper.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).drop 5).drop 2).take 1).step).drop 40).good :=
  (b 20 (b 10 (b 5 l l) (b 5 l (b 2 l (b 1 l l)))) (b 10 (b 5 (b 2 l (b 1 l l)) (b 2 l (b 1 l l))) (b 5 (b 2 l l) (b 3 l l))))

end LangtonsAnt.RankPorts.TwinWall
