import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob062 : (((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).take 2).drop 1).step).drop 72).drop 36).take 18).good :=
  (b 9 (b 4 (b 2 l l) (b 2 (b 1 l (d (b 2 l l))) l)) (b 4 (b 2 (b 1 l (d (b 2 l l))) l) (b 2 l l)))


theorem AmberJob063 : (((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).take 2).drop 1).step).drop 72).drop 36).drop 18).good :=
  (b 9 (b 4 (b 2 l (b 1 l l)) (b 2 l (b 1 l l))) (b 4 l l))


theorem AmberJob064 : (((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).take 1).good :=
  l


theorem AmberJob065 : ((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).take 1).step).take 18).good :=
  (b 9 (b 4 (b 2 l l) (b 2 l (b 1 l (b 1 l (d (b 3 l (b 2 l l))))))) (b 4 (b 2 (b 1 l (d (b 2 l l))) l) (b 2 l l)))


theorem AmberJob066 : ((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).take 1).step).drop 18).good :=
  (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l)))


theorem AmberJob067 : ((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 169).take 84).take 42).take 21).good :=
  (b 10 (b 5 (b 2 l (b 1 l l)) (b 2 l (b 1 l l))) (b 5 (b 2 l (b 1 l l)) (b 3 (b 1 l l) (b 1 l l))))


theorem AmberJob068 : ((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 169).take 84).take 42).drop 21).good :=
  (b 10 (b 5 (b 2 l (b 1 l l)) (b 2 l (b 1 l l))) (b 5 (b 2 l (b 1 l l)) (b 3 l l)))


theorem AmberJob069 : ((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 169).take 84).drop 42).take 21).good :=
  (b 10 (b 5 (b 2 l l) (b 2 l (b 1 l l))) (b 5 (b 2 l (b 1 l l)) (b 3 (b 1 l l) (b 1 l l))))

end LangtonsAnt.RankPorts.TwinWall.Amber
