import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob086 : (((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 36).good :=
  (b 18 (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 l (b 2 l l))) (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 5 l (b 2 l (b 1 l l)))))


theorem AmberJob087 : (((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).take 2).take 1).good :=
  (d (b 4 (b 2 l l) l))


theorem AmberJob088 : (((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).take 2).drop 1).step).take 18).good :=
  (b 9 (b 4 (b 2 l l) (b 2 l (b 1 l (b 1 l (d (b 2 l l)))))) (b 4 (b 2 (b 1 l (d l)) l) (b 2 (b 1 l (d (b 2 l l))) (b 1 l (b 1 (d (b 2 l l)) l)))))


theorem AmberJob089 : ((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).take 2).drop 1).step).drop 18).take 9).good :=
  (b 4 (b 2 l l) (b 2 l (b 1 l (b 1 l (d (b 4 (b 2 l l) (b 2 l l)))))))


theorem AmberJob090 : ((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).take 2).drop 1).step).drop 18).drop 9).good :=
  (b 4 (b 2 (b 1 l (d (b 2 l l))) l) (b 2 (b 1 l (d (b 5 (b 2 l l) (b 3 l l)))) (b 1 l (b 1 (d (b 4 (b 2 l l) l)) l))))


theorem AmberJob091 : (((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).take 1).good :=
  l


theorem AmberJob092 : ((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).take 1).step).take 12).good :=
  (b 6 (b 3 l l) (b 3 l l))


theorem AmberJob093 : (((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).take 1).step).drop 12).take 6).good :=
  (b 3 (b 1 l (b 1 l (d (b 5 (b 2 l l) (b 3 l l))))) (b 1 l (b 1 (d (b 4 (b 2 l l) l)) l)))

end LangtonsAnt.RankPorts.TwinWall.Amber
