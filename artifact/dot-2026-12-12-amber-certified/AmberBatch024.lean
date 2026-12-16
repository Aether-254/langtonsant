import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob024 : ((((((((((((((((((((ramp.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).take 3).take 1).step).take 28).good :=
  (b 14 (b 7 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 3 l (b 2 l l))))


theorem AmberJob025 : ((((((((((((((((((((ramp.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).take 3).take 1).step).drop 28).good :=
  (b 14 (b 7 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 4 l l)))


theorem AmberJob026 : ((((((((((((((((((ramp.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).take 3).drop 1).good :=
  (b 1 (d (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l)))) (d (b 2 l l)))


theorem AmberJob027 : (((((((((((((((((((((ramp.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).take 1).step).take 49).take 24).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))


theorem AmberJob028 : (((((((((((((((((((((ramp.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).take 1).step).take 49).drop 24).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))


theorem AmberJob029 : (((((((((((((((((((((ramp.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).take 1).step).drop 49).take 25).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))


theorem AmberJob030 : (((((((((((((((((((((ramp.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).take 1).step).drop 49).drop 25).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))


theorem AmberJob031 : ((((((((((((((((((ramp.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).drop 1).good :=
  (b 1 l l)

end LangtonsAnt.RankPorts.TwinWall.Amber
