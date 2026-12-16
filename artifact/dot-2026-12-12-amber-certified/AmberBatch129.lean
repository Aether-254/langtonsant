import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob129 : ((((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).drop 1).drop 1).step).drop 1).step).take 2).take 1).step).take 60).drop 30).good :=
  (b 15 (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) l)) (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))


theorem AmberJob130 : ((((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).drop 1).drop 1).step).drop 1).step).take 2).take 1).step).drop 60).take 30).good :=
  (b 15 (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))


theorem AmberJob131 : ((((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).drop 1).drop 1).step).drop 1).step).take 2).take 1).step).drop 60).drop 30).good :=
  (b 15 (b 7 (b 3 l l) (b 4 (b 2 l l) l)) (b 7 (b 3 l l) (b 4 (b 2 l l) l)))


theorem AmberJob132 : (((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).drop 1).drop 1).step).drop 1).step).take 2).drop 1).good :=
  l


theorem AmberJob133 : (((((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).drop 1).drop 1).step).drop 1).step).drop 2).take 1).step).take 108).take 54).take 27).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 3 l (b 2 l l))))


theorem AmberJob134 : (((((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).drop 1).drop 1).step).drop 1).step).drop 2).take 1).step).take 108).take 54).drop 27).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 3 l (b 2 l l))))


theorem AmberJob135 : (((((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).drop 1).drop 1).step).drop 1).step).drop 2).take 1).step).take 108).drop 54).take 27).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 3 l (b 2 l l))))

end LangtonsAnt.RankPorts.TwinWall.Amber
