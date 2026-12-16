import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob082 : (((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).take 2).drop 1).good :=
  (d (b 14 (b 7 (b 3 l (b 2 l l)) (b 3 l (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l (b 1 l l))))))


theorem AmberJob083 : (((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 35).good :=
  (b 17 (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))


theorem AmberJob084 : (((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 35).good :=
  (b 17 (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 9 (b 4 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))


theorem AmberJob085 : (((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 36).good :=
  (b 18 (b 9 (b 4 (b 2 l l) (b 2 l (b 1 l l))) (b 4 (b 2 l l) (b 2 l (b 1 l l)))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))

end LangtonsAnt.RankPorts.TwinWall.Amber
