import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob158 : (((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 39).drop 19).take 10).drop 5).drop 2).good :=
  (b 1 (d (b 6 (b 3 l l) (b 3 l l))) (b 1 (d (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))) l))


theorem AmberJob159 : (((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 39).drop 19).drop 10).good :=
  (b 5 (b 2 l l) (b 2 (b 1 l (d (b 7 (b 3 (b 1 l l) (b 2 l l)) (b 3 l (b 2 l l))))) (b 1 (d (b 6 (b 3 l (b 1 l l)) (b 3 (b 1 l l) (b 2 l l)))) l)))


theorem AmberJob160 : (((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).take 9).good :=
  (b 4 (b 2 l l) (b 2 l (b 1 l (b 1 (d (b 2 l l)) l))))


theorem AmberJob161 : (((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).drop 9).take 5).take 2).good :=
  (b 1 (d l) (d (b 2 l l)))


theorem AmberJob162 : ((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).drop 9).take 5).drop 2).take 1).step).take 28).good :=
  (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l (b 2 l l))))


theorem AmberJob163 : ((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).drop 9).take 5).drop 2).take 1).step).drop 28).good :=
  (b 14 (b 7 (b 3 l (b 2 l l)) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l)))

end LangtonsAnt.RankPorts.TwinWall.Amber
