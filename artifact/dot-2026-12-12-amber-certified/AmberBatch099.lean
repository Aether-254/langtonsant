import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob099 : ((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 109).drop 54).drop 27).take 14).good :=
  (b 7 (b 3 (b 1 l l) (b 2 l l)) (b 3 l (b 2 l l)))


theorem AmberJob100 : (((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 109).drop 54).drop 27).drop 14).take 7).good :=
  (b 3 (b 1 l (b 1 (d l) (d (b 7 (b 3 l (b 2 l l)) (b 4 l (b 2 l l)))))) (b 2 l l))


theorem AmberJob101 : ((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 109).drop 54).drop 27).drop 14).drop 7).take 3).good :=
  l


theorem AmberJob102 : ((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 109).drop 54).drop 27).drop 14).drop 7).drop 3).good :=
  (b 2 l (b 1 (d (b 17 (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))) l))


theorem AmberJob103 : (((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).take 55).take 27).good :=
  (b 13 (b 6 (b 3 l (b 1 l (b 1 (d (b 3 l l)) l))) (b 3 l (b 2 (b 1 l (d (b 1 l (d l)))) l))) (b 7 (b 3 l (b 2 l l)) (b 3 l l)))


theorem AmberJob104 : (((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).take 55).drop 27).good :=
  (b 14 (b 7 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l l) (b 3 l l)))

end LangtonsAnt.RankPorts.TwinWall.Amber
