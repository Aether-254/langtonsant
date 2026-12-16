import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob016 : (((((((((((((((((((ramp.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).drop 1).drop 1).good :=
  l


theorem AmberJob017 : (((((((((ramp.work).take 1).step).take 8).take 4).drop 2).take 1).step).take 38).good :=
  (b 19 (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))))


theorem AmberJob018 : ((((((((((ramp.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).take 19).good :=
  (b 9 (b 4 (b 2 l l) (b 2 (b 1 l l) l)) (b 5 (b 2 l l) (b 2 l l)))


theorem AmberJob019 : (((((((((((ramp.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).take 10).good :=
  (b 5 (b 2 l (b 1 l (b 1 l (d (b 2 l l))))) (b 2 (b 1 (d (b 3 l l)) l) (b 1 l (b 1 (d (b 4 l l)) l))))


theorem AmberJob020 : ((((((((((((ramp.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).take 5).good :=
  (b 2 l (b 1 l l))


theorem AmberJob021 : (((((((((((((ramp.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).drop 5).take 2).good :=
  (b 1 l (d (b 3 l l)))


theorem AmberJob022 : ((((((((((((((ramp.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).take 1).good :=
  (d (b 3 l (b 2 (b 1 (d (b 4 (b 2 l l) (b 2 l l))) l) l)))


theorem AmberJob023 : (((((((((((((((ramp.work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).take 1).good :=
  l

end LangtonsAnt.RankPorts.TwinWall.Amber
