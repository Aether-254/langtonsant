import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob113 : ((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 19).drop 9).take 5).drop 2).drop 1).take 1).good :=
  l


theorem AmberJob114 : (((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 19).drop 9).take 5).drop 2).drop 1).drop 1).step).take 2).take 1).good :=
  (d (d (b 8 (b 4 (b 2 l (b 1 l (d (b 5 (b 2 l l) l)))) (b 2 l l)) (b 4 (b 2 l (b 1 l (d (b 4 l l)))) (b 2 l (b 1 l (d (b 6 (b 3 l l) (b 3 (b 1 l (b 1 (d l) l)) l)))))))))


theorem AmberJob115 : (((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 19).drop 9).take 5).drop 2).drop 1).drop 1).step).take 2).drop 1).good :=
  (d (d (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l)))))


theorem AmberJob116 : (((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 19).drop 9).take 5).drop 2).drop 1).drop 1).step).drop 2).take 1).good :=
  l


theorem AmberJob117 : (((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 19).drop 9).take 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 1).good :=
  l


theorem AmberJob118 : (((((((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 19).drop 9).take 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 1).take 1).step).take 64).take 32).good :=
  (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l)))


theorem AmberJob119 : (((((((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 19).drop 9).take 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 1).take 1).step).take 64).drop 32).good :=
  (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l)))


theorem AmberJob120 : ((((((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 19).drop 9).take 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 1).take 1).step).drop 64).good :=
  (b 32 (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) l)) (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))))

end LangtonsAnt.RankPorts.TwinWall.Amber
