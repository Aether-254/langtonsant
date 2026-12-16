import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob105 : (((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).take 27).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 (b 1 l (b 1 (d (b 2 l (b 1 l (d (b 7 (b 3 l l) (b 3 l l)))))) l)) (b 2 l l)) (b 3 l l)))


theorem AmberJob106 : ((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).take 3).good :=
  (b 1 l l)


theorem AmberJob107 : ((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).take 7).good :=
  (b 3 l l)


theorem AmberJob108 : (((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).take 4).good :=
  l


theorem AmberJob109 : (((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).take 19).good :=
  (b 9 (b 4 l (b 2 l l)) (b 5 (b 2 l l) l))


theorem AmberJob110 : ((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 19).take 9).good :=
  (b 4 l l)


theorem AmberJob111 : ((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 19).drop 9).take 5).take 2).good :=
  l


theorem AmberJob112 : (((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 19).drop 9).take 5).drop 2).take 1).good :=
  l

end LangtonsAnt.RankPorts.TwinWall.Amber
