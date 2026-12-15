import SunsetSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Sunset
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem SunsetJob092 : ((((((((((((lowerProbe.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).drop 1).good :=
  (b 1 l (d (b 4 (b 2 (b 1 (d (b 4 l l)) l) (b 1 (d (b 4 l l)) l)) (b 2 l (b 1 l (b 1 (d (b 4 l (b 2 l l))) (d (b 4 l (b 2 l l)))))))))


theorem SunsetJob093 : ((((((((((lowerProbe.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).take 6).good :=
  l


theorem SunsetJob094 : (((((((((((lowerProbe.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).take 3).good :=
  l


theorem SunsetJob095 : ((((((((((((lowerProbe.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).take 1).good :=
  (d (b 6 (b 3 l l) (b 3 (b 1 (d (b 7 (b 3 l l) (b 3 l l))) l) (b 1 (d l) l))))


theorem SunsetJob096 : (((((((((((((lowerProbe.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).take 1).good :=
  l


theorem SunsetJob097 : ((((((((((((((lowerProbe.work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).good :=
  (b 2 l (b 1 l (b 1 (d (b 3 l (b 1 l (b 1 (d (b 6 l l)) l)))) (d (b 1 (d (b 6 l l)) (b 1 (d (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l)))) l))))))


theorem SunsetJob098 : ((((lowerProbe.work).drop 1).step).drop 2).good :=
  l

end LangtonsAnt.RankPorts.TwinWall.Sunset
