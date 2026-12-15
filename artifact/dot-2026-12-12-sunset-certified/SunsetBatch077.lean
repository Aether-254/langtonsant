import SunsetSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Sunset
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem SunsetJob077 : (((((((lowerProbe.work).take 1).step).take 8).drop 4).drop 2).drop 1).good :=
  (d (b 14 (b 7 (b 3 l l) (b 3 l (b 2 l (b 1 l l)))) (b 7 (b 3 l l) (b 3 (b 1 (d (b 2 l l)) l) (b 2 l (b 1 (d (b 2 l (b 1 l (b 1 (d (b 3 l l)) l)))) l))))))


theorem SunsetJob078 : ((((((lowerProbe.work).take 1).step).drop 8).take 4).take 2).good :=
  l


theorem SunsetJob079 : (((((((lowerProbe.work).take 1).step).drop 8).take 4).drop 2).take 1).good :=
  (d (b 5 l (b 2 l l)))


theorem SunsetJob080 : (((((((lowerProbe.work).take 1).step).drop 8).take 4).drop 2).drop 1).good :=
  (d (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l (b 2 l (b 1 l (d (b 2 l l))))) (b 3 l (b 2 (b 1 l l) (b 1 (d (b 2 l (b 1 (d (b 3 l l)) l))) l))))))


theorem SunsetJob081 : (((((lowerProbe.work).take 1).step).drop 8).drop 4).good :=
  (b 2 l (b 1 l (d (b 4 (b 2 (b 1 (d (b 8 (b 4 l l) (b 4 l l))) l) (b 1 l (d (b 6 (b 3 l l) (b 3 l l))))) (b 2 l (b 1 l l))))))


theorem SunsetJob082 : (((((lowerProbe.work).drop 1).step).take 2).take 1).good :=
  (d (b 5 (b 2 (b 1 (d (b 8 (b 4 l l) (b 4 (b 2 l l) (b 2 l (b 1 l l))))) l) l) (b 2 (b 1 (d (b 3 l l)) l) l)))


theorem SunsetJob083 : ((((((((((lowerProbe.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).take 9).good :=
  (b 4 l (b 2 l l))

end LangtonsAnt.RankPorts.TwinWall.Sunset
