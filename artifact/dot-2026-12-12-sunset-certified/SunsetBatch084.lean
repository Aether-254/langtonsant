import SunsetSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Sunset
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem SunsetJob084 : (((((((((((lowerProbe.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).take 5).good :=
  (b 2 l (b 1 l (b 1 l (d (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 4 l l)))))))


theorem SunsetJob085 : (((((((((((lowerProbe.work).drop 1).step).take 2).drop 1).step).take 1).step).take 19).drop 9).drop 5).good :=
  (b 2 (b 1 (d (b 2 l l)) l) (b 1 (d (b 7 (b 3 l l) (b 4 l l))) (b 1 (d l) l)))


theorem SunsetJob086 : ((((((((((lowerProbe.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).take 9).good :=
  (b 4 l (b 2 l l))


theorem SunsetJob087 : ((((((((((lowerProbe.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).good :=
  (b 5 (b 2 l (b 1 l (b 1 (d (b 4 l l)) (d (b 3 l (b 2 l l)))))) (b 2 (b 1 l (d (b 7 (b 3 l l) l))) (b 1 (d (b 4 (b 2 l l) (b 2 l l))) (b 1 l l))))


theorem SunsetJob088 : ((((((((((lowerProbe.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).good :=
  (b 3 l l)


theorem SunsetJob089 : (((((((((((lowerProbe.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).take 3).good :=
  (b 1 l (b 1 (d (b 6 (b 3 l l) (b 3 l l))) l))


theorem SunsetJob090 : ((((((((((((((lowerProbe.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).take 25).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))


theorem SunsetJob091 : ((((((((((((((lowerProbe.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).drop 25).good :=
  (b 13 (b 6 (b 3 (b 1 l l) l) (b 3 l (b 2 (b 1 (d l) l) l))) (b 6 (b 3 l (b 1 l l)) (b 3 l l)))

end LangtonsAnt.RankPorts.TwinWall.Sunset
