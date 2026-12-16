import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob121 : ((((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 19).drop 9).take 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 1).drop 1).good :=
  (d (b 6 (b 3 l l) (b 3 l l)))


theorem AmberJob122 : (((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 19).drop 9).drop 5).good :=
  l


theorem AmberJob123 : (((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).take 5).good :=
  l


theorem AmberJob124 : ((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).take 3).good :=
  l


theorem AmberJob125 : (((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).take 1).good :=
  l


theorem AmberJob126 : ((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).drop 1).take 1).good :=
  (d (b 1 l (b 1 l (d (d (b 18 (b 9 (b 4 l (b 2 l l)) (b 4 l (b 2 l l))) (b 9 (b 4 l (b 2 l (b 1 l l))) (b 4 l l))))))))


theorem AmberJob127 : ((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).drop 1).drop 1).step).take 1).good :=
  (d (b 1 l (b 1 (d (b 3 l l)) (d (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l)))))))


theorem AmberJob128 : ((((((((((((((((((((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 5).drop 3).drop 1).drop 1).step).drop 1).step).take 2).take 1).step).take 60).take 30).good :=
  (b 15 (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))

end LangtonsAnt.RankPorts.TwinWall.Amber
