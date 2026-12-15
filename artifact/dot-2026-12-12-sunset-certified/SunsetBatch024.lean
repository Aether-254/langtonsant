import SunsetSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Sunset
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem SunsetJob024 : ((((((upperSweep.work).take 1).step).drop 8).take 4).take 2).good :=
  (b 1 l (d (b 4 (b 2 (b 1 l (d (b 5 (b 2 l l) l))) l) (b 2 (b 1 l (d (b 4 l l))) (b 1 l (d (b 6 (b 3 l l) (b 3 l l))))))))


theorem SunsetJob025 : (((((((((upperSweep.work).take 1).step).drop 8).take 4).drop 2).take 1).step).take 5).good :=
  (b 2 l (b 1 l (b 1 l (d (b 3 l l)))))


theorem SunsetJob026 : ((((((((((upperSweep.work).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).take 2).good :=
  l


theorem SunsetJob027 : ((((((((((upperSweep.work).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).good :=
  (b 1 (d (b 6 (b 3 l l) (b 3 l l))) (b 1 l (d (b 5 (b 2 l (b 1 l (b 1 l (d (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 l (b 3 l l))))))) (b 3 l (b 1 (d (b 6 (b 3 l l) (b 3 l l))) l))))))


theorem SunsetJob028 : (((((((upperSweep.work).take 1).step).drop 8).take 4).drop 2).drop 1).good :=
  l


theorem SunsetJob029 : (((((upperSweep.work).take 1).step).drop 8).drop 4).good :=
  (b 2 l l)


theorem SunsetJob030 : (((((((((upperSweep.work).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).good :=
  (d (b 4 l l))


theorem SunsetJob031 : (((((((((upperSweep.work).drop 1).step).take 2).take 1).step).take 5).take 2).drop 1).good :=
  (d (b 24 (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))))

end LangtonsAnt.RankPorts.TwinWall.Sunset
