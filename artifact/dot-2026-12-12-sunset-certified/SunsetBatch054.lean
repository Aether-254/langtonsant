import SunsetSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Sunset
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem SunsetJob054 : ((((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).drop 24).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 (b 1 l l) l)))


theorem SunsetJob055 : (((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).drop 1).good :=
  (d (b 6 (b 3 l l) (b 3 l l)))


theorem SunsetJob056 : (((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 29).good :=
  (b 14 (b 7 (b 3 l (b 2 l l)) (b 3 l l)) (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) (b 2 (b 1 l (d (b 2 l l))) l))))


theorem SunsetJob057 : (((((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 29).take 14).take 7).good :=
  (b 3 l (b 2 l l))


theorem SunsetJob058 : (((((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 29).take 14).drop 7).good :=
  (b 3 (b 1 (d (b 2 l l)) l) (b 2 (b 1 l (d (b 21 (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l))) (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l)))))) l))


theorem SunsetJob059 : ((((((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 29).drop 14).take 7).take 3).good :=
  (b 1 (d (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))) (b 1 (d (b 4 l l)) (d (b 8 (b 4 l l) (b 4 l l)))))


theorem SunsetJob060 : ((((((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 29).drop 14).take 7).drop 3).good :=
  (b 2 l l)

end LangtonsAnt.RankPorts.TwinWall.Sunset
