import SunsetSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Sunset
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem SunsetJob046 : ((((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 48).drop 24).good :=
  (b 12 (b 6 (b 3 (b 1 l (b 1 (d (b 3 l l)) l)) l) (b 3 (b 1 l (b 1 (d l) l)) l)) (b 6 (b 3 l l) (b 3 l l)))


theorem SunsetJob047 : (((((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).take 12).good :=
  (b 6 (b 3 l l) (b 3 (b 1 l (b 1 l l)) l))


theorem SunsetJob048 : ((((((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).take 6).good :=
  (b 3 l l)


theorem SunsetJob049 : (((((((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).take 3).good :=
  (b 1 l (b 1 l l))


theorem SunsetJob050 : ((((((((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).take 1).good :=
  l


theorem SunsetJob051 : (((((((((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).take 1).good :=
  l


theorem SunsetJob052 : (((((((((((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).take 7).good :=
  (b 3 l l)


theorem SunsetJob053 : (((((((((((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 7).good :=
  (b 4 l (b 2 (b 1 (d (b 11 (b 5 l (b 3 l l)) (b 6 l (b 3 l l)))) (d (b 5 l (b 3 l (b 1 l (b 1 l (d (d (b 2 l l))))))))) (b 1 (d (b 2 l l)) (d (b 3 l (b 2 l l))))))

end LangtonsAnt.RankPorts.TwinWall.Sunset
