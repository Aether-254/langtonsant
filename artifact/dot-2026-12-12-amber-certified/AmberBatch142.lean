import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob142 : ((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).good :=
  (b 1 (d (b 2 (b 1 l l) l)) (d (b 4 l (b 2 l (b 1 l (b 1 l (d (b 2 l (b 1 l l)))))))))


theorem AmberJob143 : ((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).drop 1).good :=
  l


theorem AmberJob144 : (((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).drop 2).good :=
  l


theorem AmberJob145 : (((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).drop 7).good :=
  (b 3 l (b 2 l (b 1 l l)))


theorem AmberJob146 : ((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).drop 14).good :=
  (b 7 (b 3 l (b 2 l l)) (b 3 l (b 2 l l)))


theorem AmberJob147 : ((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).drop 1).step).take 9).take 4).good :=
  (b 2 l (b 1 l (d (b 2 l l))))


theorem AmberJob148 : (((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).drop 1).step).take 9).drop 4).take 2).good :=
  l


theorem AmberJob149 : (((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).drop 1).step).take 9).drop 4).drop 2).good :=
  (b 1 l (b 1 (d (b 18 (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))) l))

end LangtonsAnt.RankPorts.TwinWall.Amber
