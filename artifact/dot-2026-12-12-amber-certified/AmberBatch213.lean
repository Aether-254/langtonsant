import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob213 : (((((((((((ramp.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).drop 3).good :=
  (b 1 l (b 1 l (d (b 19 (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))) (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l (b 1 l l))))))))


theorem AmberJob214 : ((((((((((ramp.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).good :=
  (b 3 (b 1 (d (b 9 (b 4 l (b 2 l l)) (b 4 l l))) l) l)


theorem AmberJob215 : (((((((((ramp.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).good :=
  (b 6 l l)


theorem AmberJob216 : ((((ramp.work).drop 1).step).drop 2).good :=
  l

end LangtonsAnt.RankPorts.TwinWall.Amber
