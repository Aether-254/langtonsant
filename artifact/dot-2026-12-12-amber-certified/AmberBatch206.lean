import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob206 : (((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 9).good :=
  (b 4 (b 2 l (b 1 (d (b 3 (b 1 l l) l)) l)) (b 2 l (b 1 (d (b 6 (b 3 (b 1 l (b 1 l l)) l) (b 3 l (b 1 l (b 1 l l))))) l)))


theorem AmberJob207 : (((((((((ramp.work).drop 1).step).take 2).drop 1).step).take 1).step).take 12).good :=
  (b 6 (b 3 (b 1 l (b 1 (d (b 2 l l)) (d l))) l) l)


theorem AmberJob208 : (((((((((ramp.work).drop 1).step).take 2).drop 1).step).take 1).step).drop 12).good :=
  (b 6 (b 3 (b 1 l (b 1 l l)) (b 1 l (b 1 l (d (b 6 (b 3 l l) (b 3 l l)))))) (b 3 (b 1 (d (b 3 l (b 2 l l))) l) l))


theorem AmberJob209 : ((((((((((((ramp.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).take 3).take 1).good :=
  l


theorem AmberJob210 : (((((((((((((((ramp.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).take 3).drop 1).take 1).step).take 22).good :=
  (b 11 (b 5 (b 2 l (b 1 l l)) (b 3 (b 1 l l) (b 1 l l))) (b 5 (b 2 l (b 1 l l)) (b 3 (b 1 l l) l)))


theorem AmberJob211 : (((((((((((((((ramp.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).take 3).drop 1).take 1).step).drop 22).good :=
  (b 11 (b 5 (b 2 l (b 1 l l)) (b 3 (b 1 l l) (b 1 l l))) (b 5 (b 2 l (b 1 l l)) (b 3 (b 1 l l) l)))


theorem AmberJob212 : (((((((((((((ramp.work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).take 3).drop 1).drop 1).good :=
  (d (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 5 (b 2 l l) (b 3 l l))))

end LangtonsAnt.RankPorts.TwinWall.Amber
