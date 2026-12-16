import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob008 : ((((((((((((((((((((ramp.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).take 3).take 1).step).take 28).good :=
  (b 14 (b 7 (b 3 l (b 2 l l)) (b 3 l (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 3 l (b 2 l l))))


theorem AmberJob009 : ((((((((((((((((((((ramp.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).take 3).take 1).step).drop 28).good :=
  (b 14 (b 7 (b 3 l (b 2 l l)) (b 3 l (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) l)))


theorem AmberJob010 : ((((((((((((((((((ramp.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).take 3).drop 1).good :=
  (b 1 (d (b 2 l l)) l)


theorem AmberJob011 : ((((((((((((((((((ramp.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).take 1).good :=
  (d (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))


theorem AmberJob012 : ((((((((((((((((((((((ramp.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 49).take 24).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))


theorem AmberJob013 : ((((((((((((((((((((((ramp.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).drop 1).take 1).step).take 49).drop 24).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l (b 2 l l))))


theorem AmberJob014 : ((((((((((((((((((((((ramp.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).drop 1).take 1).step).drop 49).take 25).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))


theorem AmberJob015 : ((((((((((((((((((((((ramp.work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 38).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).drop 3).drop 1).take 1).step).drop 49).drop 25).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))

end LangtonsAnt.RankPorts.TwinWall.Amber
