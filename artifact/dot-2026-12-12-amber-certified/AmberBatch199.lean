import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob199 : ((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 9).drop 4).drop 2).drop 1).take 1).step).drop 189).take 95).drop 47).take 24).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))


theorem AmberJob200 : ((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 9).drop 4).drop 2).drop 1).take 1).step).drop 189).take 95).drop 47).drop 24).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))


theorem AmberJob201 : ((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 9).drop 4).drop 2).drop 1).take 1).step).drop 189).drop 95).take 47).take 23).good :=
  (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))


theorem AmberJob202 : ((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 9).drop 4).drop 2).drop 1).take 1).step).drop 189).drop 95).take 47).drop 23).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))


theorem AmberJob203 : ((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 9).drop 4).drop 2).drop 1).take 1).step).drop 189).drop 95).drop 47).take 24).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))


theorem AmberJob204 : ((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 9).drop 4).drop 2).drop 1).take 1).step).drop 189).drop 95).drop 47).drop 24).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))


theorem AmberJob205 : (((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 9).drop 4).drop 2).drop 1).drop 1).good :=
  l

end LangtonsAnt.RankPorts.TwinWall.Amber
