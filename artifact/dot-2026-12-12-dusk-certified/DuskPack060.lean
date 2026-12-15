import DuskProbe

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem DuskJob060 : (((((((((((((deeper.work).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).step).drop 55).take 27).take 13).good :=
  (b 6 (b 3 (b 1 (d (b 5 (b 2 l l) (b 2 l (b 1 l l)))) l) l) (b 3 l (b 2 l (b 1 l l))))


theorem DuskJob061 : (((((((((((((((deeper.work).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).step).drop 55).take 27).drop 13).take 7).take 3).good :=
  (b 1 (d (b 2 l l)) l)


theorem DuskJob062 : (((((((((((((((deeper.work).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).step).drop 55).take 27).drop 13).take 7).drop 3).good :=
  (b 2 (b 1 (d (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l)))) (d (b 4 (b 2 l l) (b 2 l l)))) l)

end LangtonsAnt.RankPorts.TwinWall
