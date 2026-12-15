import SunsetSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Sunset
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem SunsetJob000 : (((((((upperSweep.work).take 1).step).take 8).take 4).take 2).take 1).good :=
  l


theorem SunsetJob001 : (((((((((upperSweep.work).take 1).step).take 8).take 4).take 2).drop 1).step).take 25).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l (b 2 l l))))


theorem SunsetJob002 : ((((((((((upperSweep.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 25).take 12).good :=
  (b 6 (b 3 l l) (b 3 l l))


theorem SunsetJob003 : (((((((((((upperSweep.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 25).drop 12).take 6).good :=
  (b 3 l l)


theorem SunsetJob004 : ((((((((((((upperSweep.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 25).drop 12).drop 6).take 3).good :=
  (b 1 l l)


theorem SunsetJob005 : (((((((((((((upperSweep.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 25).drop 12).drop 6).drop 3).take 2).good :=
  l


theorem SunsetJob006 : ((((((((((((((upperSweep.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 25).drop 12).drop 6).drop 3).drop 2).take 1).good :=
  (d (b 4 l l))


theorem SunsetJob007 : ((((((((((((((((upperSweep.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 25).drop 12).drop 6).drop 3).drop 2).drop 1).step).take 2).good :=
  (b 1 l (d (b 2 l l)))

end LangtonsAnt.RankPorts.TwinWall.Sunset
