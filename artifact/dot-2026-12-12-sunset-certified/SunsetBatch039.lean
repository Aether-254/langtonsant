import SunsetSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Sunset
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem SunsetJob039 : (((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).take 2).drop 1).step).take 18).good :=
  (b 9 (b 4 (b 2 l l) (b 2 l (b 1 l (b 1 l (d (b 2 l l)))))) (b 4 (b 2 (b 1 l (d l)) l) (b 2 (b 1 l (d l)) (b 1 l (b 1 (d l) l)))))


theorem SunsetJob040 : (((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).take 2).drop 1).step).drop 18).good :=
  (b 9 (b 4 (b 2 l l) (b 2 l (b 1 l (b 1 l (d (b 3 l l)))))) (b 4 (b 2 (b 1 l (d l)) l) (b 2 (b 1 l (d (b 4 (b 2 l l) (b 2 l l)))) (b 1 l (b 1 (d (b 3 l l)) l)))))


theorem SunsetJob041 : (((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).take 1).good :=
  l


theorem SunsetJob042 : ((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).take 1).step).take 12).good :=
  (b 6 (b 3 l l) (b 3 l l))


theorem SunsetJob043 : (((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).take 1).step).drop 12).take 6).good :=
  (b 3 (b 1 l (b 1 l (d (b 5 (b 2 l l) (b 3 l l))))) (b 1 l (b 1 (d (b 4 (b 2 l l) l)) l)))


theorem SunsetJob044 : (((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).take 1).step).drop 12).drop 6).good :=
  (b 3 (b 1 l (b 1 l (d (b 5 (b 2 l l) (b 2 l (b 1 l (b 1 (d (b 8 (b 4 l l) (b 4 l l))) l))))))) (b 1 l (b 1 (d (b 4 (b 2 l l) (b 2 l (b 1 l l)))) l)))


theorem SunsetJob045 : ((((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 48).take 24).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))

end LangtonsAnt.RankPorts.TwinWall.Sunset
