import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob136 : (((((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).drop 1).drop 1).step).drop 1).step).drop 2).take 1).step).take 108).drop 54).drop 27).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 3 l (b 2 l l))))


theorem AmberJob137 : (((((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).drop 1).drop 1).step).drop 1).step).drop 2).take 1).step).drop 108).take 54).take 27).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l (b 2 l (b 1 (d (b 2 l l)) l))) (b 3 l (b 2 l l))))


theorem AmberJob138 : (((((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).drop 1).drop 1).step).drop 1).step).drop 2).take 1).step).drop 108).take 54).drop 27).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l (b 1 l (d (b 3 l (b 1 (d (b 4 (b 2 l l) (b 2 l l))) l))))))) (b 7 (b 3 l (b 2 l l)) (b 3 l (b 2 l l))))


theorem AmberJob139 : (((((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).drop 1).drop 1).step).drop 1).step).drop 2).take 1).step).drop 108).drop 54).take 27).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l l) (b 3 l l)))


theorem AmberJob140 : (((((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).drop 1).drop 1).step).drop 1).step).drop 2).take 1).step).drop 108).drop 54).drop 27).good :=
  (b 14 (b 7 (b 3 l l) (b 3 (b 1 l (b 1 l l)) l)) (b 7 (b 3 (b 1 l (b 1 (d (b 2 l l)) l)) l) (b 3 l (b 2 l (b 1 l (d (b 3 l l)))))))


theorem AmberJob141 : (((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).drop 1).drop 1).step).drop 1).step).drop 2).drop 1).good :=
  (d (b 6 (b 3 l l) (b 3 l l)))

end LangtonsAnt.RankPorts.TwinWall.Amber
