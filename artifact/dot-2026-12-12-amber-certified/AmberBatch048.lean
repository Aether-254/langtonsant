import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob048 : (((((((((ramp.work).take 1).step).drop 8).take 4).take 2).drop 1).step).drop 4).good :=
  (b 2 (b 1 l (d (b 8 (b 4 l (b 2 l l)) (b 4 (b 2 l l) l)))) (b 1 l (d (b 8 (b 4 (b 2 l l) l) (b 4 l l)))))


theorem AmberJob049 : (((((((((ramp.work).take 1).step).drop 8).take 4).drop 2).take 1).step).take 5).good :=
  (b 2 l (b 1 (d (b 3 l l)) (b 1 l (d (b 4 l (b 2 l l))))))


theorem AmberJob050 : ((((((((((ramp.work).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).take 2).good :=
  l


theorem AmberJob051 : (((((((((((ramp.work).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).take 1).good :=
  (d (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))))


theorem AmberJob052 : ((((((((((((ramp.work).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).drop 1).take 1).good :=
  l


theorem AmberJob053 : ((((((((((((((ramp.work).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 6).good :=
  (b 3 l (b 1 l (b 1 l (d (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 l (b 3 l l)))))))


theorem AmberJob054 : (((((((((((((((ramp.work).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 6).take 3).good :=
  (b 1 l (b 1 (d (b 15 (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) l)) (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))) l))


theorem AmberJob055 : (((((((((((((((ramp.work).take 1).step).drop 8).take 4).drop 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 6).drop 3).good :=
  (b 1 (d (b 6 (b 3 l l) (b 3 l l))) (b 1 l (d (b 18 (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 l l))))))

end LangtonsAnt.RankPorts.TwinWall.Amber
