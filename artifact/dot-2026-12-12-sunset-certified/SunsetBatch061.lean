import SunsetSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Sunset
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem SunsetJob061 : (((((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 29).drop 14).drop 7).good :=
  (b 4 (b 2 l l) (b 2 (b 1 l l) (b 1 l (d (b 2 (b 1 (d (b 3 l l)) l) (b 1 l (d (b 4 l (b 2 l l)))))))))


theorem SunsetJob062 : (((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 8).good :=
  (b 4 (b 2 l (b 1 l (d (b 7 (b 3 l l) (b 4 l (b 2 l l)))))) (b 2 (b 1 l (d l)) (b 1 l (d (b 9 (b 4 l (b 2 l l)) (b 5 (b 2 l l) l))))))


theorem SunsetJob063 : (((((((((((((((upperSweep.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 8).good :=
  (b 4 (b 2 l (b 1 l (d l))) (b 2 l (b 1 l (d (b 6 (b 3 l l) (b 3 l (b 1 l (b 1 l l))))))))


theorem SunsetJob064 : (((((((upperSweep.work).drop 1).step).take 2).drop 1).step).take 1).good :=
  (d (b 12 (b 6 (b 3 l l) l) (b 6 (b 3 l l) (b 3 l l))))


theorem SunsetJob065 : ((((((((((upperSweep.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).good :=
  (b 3 (b 1 l (b 1 l l)) (b 1 l (b 1 l (d (b 19 (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))) (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))))))))


theorem SunsetJob066 : ((((((((((upperSweep.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).good :=
  (b 3 (b 1 (d (b 9 (b 4 l (b 2 l l)) (b 4 l l))) l) l)


theorem SunsetJob067 : (((((((((upperSweep.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).good :=
  (b 6 l l)


theorem SunsetJob068 : ((((upperSweep.work).drop 1).step).drop 2).good :=
  l

end LangtonsAnt.RankPorts.TwinWall.Sunset
