import SunsetSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Sunset
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem SunsetJob069 : ((((((lowerProbe.work).take 1).step).take 8).take 4).take 2).good :=
  (b 1 l (d (b 18 (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 l l)) (b 9 (b 4 l l) (b 5 l l)))))


theorem SunsetJob070 : (((((((lowerProbe.work).take 1).step).take 8).take 4).drop 2).take 1).good :=
  (d (b 18 (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 l l)) (b 9 (b 4 l l) (b 5 l l))))


theorem SunsetJob071 : ((((((((((lowerProbe.work).take 1).step).take 8).take 4).drop 2).drop 1).step).take 54).take 27).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 3 l (b 2 l l))))


theorem SunsetJob072 : ((((((((((lowerProbe.work).take 1).step).take 8).take 4).drop 2).drop 1).step).take 54).drop 27).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 3 l (b 2 l l))))


theorem SunsetJob073 : ((((((((((lowerProbe.work).take 1).step).take 8).take 4).drop 2).drop 1).step).drop 54).take 27).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 (b 1 l (b 1 l l)) l)))


theorem SunsetJob074 : ((((((((((lowerProbe.work).take 1).step).take 8).take 4).drop 2).drop 1).step).drop 54).drop 27).good :=
  (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 (b 1 l l) (b 2 l l)) (b 3 l (b 2 l (b 1 l l)))))


theorem SunsetJob075 : ((((((lowerProbe.work).take 1).step).take 8).drop 4).take 2).good :=
  (b 1 l (d (b 5 (b 2 l l) l)))


theorem SunsetJob076 : (((((((lowerProbe.work).take 1).step).take 8).drop 4).drop 2).take 1).good :=
  l

end LangtonsAnt.RankPorts.TwinWall.Sunset
