import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob056 : (((((((ramp.work).take 1).step).drop 8).take 4).drop 2).drop 1).good :=
  l


theorem AmberJob057 : (((((ramp.work).take 1).step).drop 8).drop 4).good :=
  (b 2 l l)


theorem AmberJob058 : (((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).take 2).take 1).good :=
  (d (b 14 (b 7 (b 3 l (b 2 l l)) (b 3 l l)) (b 7 (b 3 l (b 2 l l)) (b 3 l l))))


theorem AmberJob059 : ((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).take 2).drop 1).step).take 72).take 36).good :=
  (b 18 (b 9 (b 4 (b 2 l l) (b 2 l (b 1 l l))) (b 4 (b 2 l l) (b 2 l l))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))


theorem AmberJob060 : ((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).take 2).drop 1).step).take 72).drop 36).good :=
  (b 18 (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 l (b 2 l l))))


theorem AmberJob061 : ((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).take 2).drop 1).step).drop 72).take 36).good :=
  (b 18 (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))

end LangtonsAnt.RankPorts.TwinWall.Amber
