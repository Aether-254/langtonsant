import SunsetSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Sunset
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem SunsetJob008 : (((((((((((((((((upperSweep.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 25).drop 12).drop 6).drop 3).drop 2).drop 1).step).drop 2).take 1).good :=
  (d (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))


theorem SunsetJob009 : (((((((((((((((((upperSweep.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 25).drop 12).drop 6).drop 3).drop 2).drop 1).step).drop 2).drop 1).good :=
  (b 1 (d (b 17 (b 8 (b 4 l l) (b 4 l (b 2 l l))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 l l)))) l)


theorem SunsetJob010 : (((((((((upperSweep.work).take 1).step).take 8).take 4).drop 2).take 1).step).take 25).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l (b 2 l l))))


theorem SunsetJob011 : ((((((((((upperSweep.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 25).take 12).good :=
  (b 6 (b 3 l l) (b 3 l l))


theorem SunsetJob012 : (((((((((((upperSweep.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 25).drop 12).take 6).good :=
  (b 3 (b 1 l (b 1 (d (b 4 l l)) l)) l)


theorem SunsetJob013 : ((((((((((((upperSweep.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 25).drop 12).drop 6).take 3).good :=
  l


theorem SunsetJob014 : (((((((((((((upperSweep.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 25).drop 12).drop 6).drop 3).take 2).good :=
  l


theorem SunsetJob015 : ((((((((((((((upperSweep.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 25).drop 12).drop 6).drop 3).drop 2).take 1).good :=
  l

end LangtonsAnt.RankPorts.TwinWall.Sunset
