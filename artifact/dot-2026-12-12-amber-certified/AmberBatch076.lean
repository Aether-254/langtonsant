import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob076 : ((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 169).take 84).take 42).drop 21).good :=
  (b 10 (b 5 (b 2 l (b 1 l l)) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l)))


theorem AmberJob077 : ((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 169).take 84).drop 42).take 21).good :=
  (b 10 (b 5 (b 2 l l) (b 2 l (b 1 l l))) (b 5 (b 2 l (b 1 l l)) (b 3 (b 1 l l) l)))


theorem AmberJob078 : ((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 169).take 84).drop 42).drop 21).good :=
  (b 10 (b 5 (b 2 l (b 1 l l)) (b 2 l (b 1 l l))) (b 5 (b 2 l (b 1 l l)) (b 3 (b 1 l l) (b 1 l l))))


theorem AmberJob079 : ((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 169).drop 84).take 42).take 21).good :=
  (b 10 (b 5 (b 2 l (b 1 l l)) (b 2 l (b 1 l l))) (b 5 (b 2 l l) (b 3 (b 1 l l) (b 1 l l))))


theorem AmberJob080 : ((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 169).drop 84).take 42).drop 21).good :=
  (b 10 (b 5 (b 2 l (b 1 l l)) (b 2 l (b 1 l l))) (b 5 (b 2 l (b 1 l l)) (b 3 (b 1 l l) l)))


theorem AmberJob081 : (((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 169).drop 84).drop 42).good :=
  (b 21 (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l))) (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 5 (b 2 l l) (b 3 l l))))

end LangtonsAnt.RankPorts.TwinWall.Amber
